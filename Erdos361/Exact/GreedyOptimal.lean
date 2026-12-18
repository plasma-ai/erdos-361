module

public import Erdos361.Exact.GreedyPairs
public import Erdos361.Exact.GreedyBudget
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact optimization over prefix containers

A repetition-avoiding prefix can fill every complementary pair greedily,
including the singleton at an even midpoint. Hence a maximum set loses
at most d choices in a container of size at most the repetition maximum
plus d. One deletion set records both prefix losses and empty pairs.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Before processing u, every selected term outside the additive closure
exceeds n - u. Thus any sum at most n - u belongs to the closure. -/
private theorem greedy_list_closure {n u : ℕ} {R : Finset ℕ} {ys : List ℕ}
    {S : AddSubmonoid ℕ} (hR : ∀ x ∈ R, x ∈ S) (hn : n ∉ S)
    (hys : ys.Pairwise (· > ·)) (hy : ∀ y ∈ ys, y ≤ n / 2 ∧ y < u) :
    let C := greedyList n R ys
    Avoids C n ∧ ∀ x ∈ C, x ∈ S ∨ n < x + u := by
  induction ys generalizing u with
  | nil =>
    refine ⟨?_, fun x hx => Or.inl (hR x hx)⟩
    intro T hT hs
    apply hn
    rw [← hs]
    exact S.sum_mem fun x hx => hR x (Finset.mem_powerset.mp hT hx)
  | cons y ys ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hys
    obtain ⟨hyn, hyu⟩ := hy y (List.mem_cons_self ..)
    obtain ⟨ha, hC⟩ := ih hs (u := y) (fun z hz =>
      ⟨(hy z (List.mem_cons_of_mem y hz)).1, hlt z hz⟩)
    let C := greedyList n R ys
    have small (T : Finset ℕ) (hT : T ∈ C.powerset) (hle : (∑ t ∈ T, t) ≤ n - y) :
        (∑ t ∈ T, t) ∈ S := by
      apply S.sum_mem
      intro x hx
      have hle' : x ≤ ∑ t ∈ T, t :=
        Finset.single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _) hx
      exact (hC x (Finset.mem_powerset.mp hT hx)).resolve_right (by omega)
    have pick : greedyPick n C y = y ∧ y ∈ S ∨
        greedyPick n C y = n - y ∧ Avoids C y := by
      unfold greedyPick
      split
      · rename_i hr
        have h := (mem_pairReachable.mp hr).2
        unfold Avoids at h
        push Not at h
        obtain ⟨T, hT, ht⟩ := h
        exact Or.inl ⟨rfl, ht ▸ small T hT (by omega)⟩
      · rename_i hr
        exact Or.inr ⟨rfl, by_contra fun h => hr (mem_pairReachable.mpr ⟨by omega, h⟩)⟩
    let p := greedyPick n C y
    change Avoids (insert p C) n ∧ ∀ x ∈ insert p C, _
    constructor
    · intro T hT ht
      have hsub := Finset.mem_powerset.mp hT
      by_cases hp : p ∈ T
      · have hrest : (∑ t ∈ T.erase p, t) + p = n :=
          (Finset.sum_erase_add _ (fun t => t) hp).trans ht
        have hTC : T.erase p ∈ C.powerset := by
          apply Finset.mem_powerset.mpr
          intro x hx
          obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left hne
        rcases pick with ⟨h, hyS⟩ | ⟨h, hay⟩
        · have he : p = y := h
          apply hn
          rw [← hrest, he]
          rw [he] at hTC hrest
          exact S.add_mem (small _ hTC (by omega)) hyS
        · have he : p = n - y := h
          exact hay _ hTC (by omega)
      · exact ha T (Finset.mem_powerset.mpr (fun _ hx =>
          (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => hp (h ▸ hx)))) ht
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · unfold p
        rcases pick with ⟨h, hyS⟩ | ⟨h, _⟩
        · exact Or.inl (h.symm ▸ hyS)
        · exact Or.inr (by omega)
      · exact (hC x hx).imp_right (fun _ => by omega)

/-- Greedy completion of a repetition-avoiding prefix fills every slot,
even if all slots are requested. -/
theorem greedy_pairs_of_closure {n E : ℕ} {R T : Finset ℕ}
    (hn : n ∉ AddSubmonoid.closure (R : Set ℕ)) :
    Avoids (greedyPairs n E R T) n := by
  let U := T ∩ Finset.Ioc E (n / 2)
  apply (greedy_list_closure (R := R) (u := n + 1)
    (fun _ hx => AddSubmonoid.subset_closure hx) hn U.sortedGT_sort.pairwise ?_).1
  intro y hy
  have hyn := (Finset.mem_Ioc.mp (Finset.mem_inter.mp ((Finset.mem_sort _).mp hy)).2).2
  exact ⟨hyn, by omega⟩

/-- Below half the prefix is the whole interval and no pairs are used. -/
private theorem greedy_pairs_size_cutoff {n M E : ℕ} {B T : Finset ℕ}
    (hM : M < n) (hE : E = min M (n - M - 1)) (hB : B ⊆ Finset.Icc 1 E)
    (hT : T ⊆ Finset.Ioc E (min M (n / 2))) :
    greedyPairs n E B T ⊆ Finset.Icc 1 M ∧ (greedyPairs n E B T).card = B.card + T.card := by
  by_cases hhalf : n / 2 ≤ M
  · rw [min_eq_right hhalf] at hT
    have h := greedy_pairs_size (by omega : 2 * E + 1 ≤ n) hB hT
    rwa [show n - E - 1 = M by omega] at h
  · have he : E = M := by omega
    rw [he, min_eq_left (by omega : M ≤ n / 2), Finset.Ioc_self] at hT
    have ht := Finset.subset_empty.mp hT
    simpa [greedyPairs, greedyList, ht, he] using hB

/-- The midpoint contributes one full slot in the distinct model. -/
theorem repetitionMaximum_add_slots_le {n M E : ℕ}
    (hM : M < n) (hE : E = min M (n - M - 1)) :
    repetitionMaximum E n + (Finset.Ioc E (min M (n / 2))).card ≤ intervalMaximumSize M n := by
  classical
  unfold repetitionMaximum
  let candidates := (Finset.Icc 1 E).powerset.filter
    (fun R : Finset ℕ => n ∉ AddSubmonoid.closure (R : Set ℕ))
  have hempty : (∅ : Finset ℕ) ∈ candidates := by
    simp [candidates, AddSubmonoid.mem_bot, show n ≠ 0 by omega]
  obtain ⟨R, hR, hmax⟩ := Finset.exists_mem_eq_sup candidates ⟨_, hempty⟩ Finset.card
  obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hR
  obtain ⟨hsub, hsize⟩ := greedy_pairs_size_cutoff hM hE
    (Finset.mem_powerset.mp hr) (Finset.Subset.refl _)
  rw [hmax, ← hsize]
  exact le_intervalMaximumSize hsub (greedy_pairs_of_closure hn)

/-- F lists discarded prefix elements and the lower indices of empty pairs. -/
def greedyLeaf (n M E : ℕ) (D F : Finset ℕ) : Finset ℕ :=
  greedyPairs n E (D \ F) (Finset.Ioc E (min M (n / 2)) \ F)

private theorem greedy_leaf_of_parts {n M E d : ℕ} {D B T : Finset ℕ}
    (hD : D ⊆ Finset.Icc 1 E) (hB : B ⊆ D) (hT : T ⊆ Finset.Ioc E (min M (n / 2)))
    (hsize : D.card + (Finset.Ioc E (min M (n / 2))).card ≤ B.card + T.card + d) :
    ∃ F ⊆ D ∪ Finset.Ioc E (min M (n / 2)), F.card ≤ d ∧
      greedyLeaf n M E D F = greedyPairs n E B T := by
  let P := Finset.Ioc E (min M (n / 2))
  let F := (D \ B) ∪ (P \ T)
  have hdp (x : ℕ) (hx : x ∈ D) : x ∉ P := fun hp =>
    (Finset.mem_Ioc.mp hp).1.not_ge (Finset.mem_Icc.mp (hD hx)).2
  refine ⟨F, Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset, ?_, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    have hb := Finset.card_sdiff_add_card_eq_card hB
    have ht := Finset.card_sdiff_add_card_eq_card hT
    unfold P
    omega
  · have hd : D \ F = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx, hf⟩ := Finset.mem_sdiff.mp hx
        exact by_contra fun h => hf (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
      · intro hx
        refine Finset.mem_sdiff.mpr ⟨hB hx, fun hf => ?_⟩
        rcases Finset.mem_union.mp hf with h | h
        · exact (Finset.mem_sdiff.mp h).2 hx
        · exact hdp x (hB hx) (Finset.mem_sdiff.mp h).1
    have hp : P \ F = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx, hf⟩ := Finset.mem_sdiff.mp hx
        exact by_contra fun h => hf (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
      · intro hx
        refine Finset.mem_sdiff.mpr ⟨hT hx, fun hf => ?_⟩
        rcases Finset.mem_union.mp hf with h | h
        · exact hdp x (Finset.mem_sdiff.mp h).1 (hT hx)
        · exact (Finset.mem_sdiff.mp h).2 hx
    change greedyPairs n E (D \ F) (P \ F) = _
    rw [hd, hp]

/-- A repetition-avoiding subset of D needs only the deletions in D outside
that subset. No pair needs to be left empty. -/
theorem greedy_container_extension {n M E d : ℕ} {D R : Finset ℕ}
    (hM : M < n) (hE : E = min M (n - M - 1))
    (hD : D ⊆ Finset.Icc 1 E) (hR : R ⊆ D) (hn : n ∉ AddSubmonoid.closure (R : Set ℕ))
    (hsize : D.card - R.card ≤ d) :
    ∃ F ⊆ D ∪ Finset.Ioc E (min M (n / 2)), F.card ≤ d ∧
      greedyLeaf n M E D F ⊆ Finset.Icc 1 M ∧ Avoids (greedyLeaf n M E D F) n ∧
      (greedyLeaf n M E D F).card = R.card + (Finset.Ioc E (min M (n / 2))).card := by
  obtain ⟨F, hF, hd, heq⟩ := greedy_leaf_of_parts (n := n) (M := M) (d := d) hD hR
    (Finset.Subset.refl _) (by omega)
  obtain ⟨hsub, hcard⟩ := greedy_pairs_size_cutoff hM hE
    (hR.trans hD) (Finset.Subset.refl _)
  refine ⟨F, hF, hd, ?_⟩
  rw [heq]
  exact ⟨hsub, greedy_pairs_of_closure hn, hcard⟩

/-- If D covers the prefix of an optimum, its excess over the repetition
maximum bounds the number of deletions needed to recover the optimum. -/
theorem greedy_container_optimal {n M E d : ℕ} {D A : Finset ℕ}
    (hM : M < n) (hE : E = min M (n - M - 1))
    (hD : D ⊆ Finset.Icc 1 E) (hsize : D.card ≤ repetitionMaximum E n + d)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n) (hmax : A.card = intervalMaximumSize M n)
    (hprefix : A ∩ Finset.Icc 1 E ⊆ D) :
    ∃ F ⊆ D ∪ Finset.Ioc E (min M (n / 2)), F.card ≤ d ∧
      greedyLeaf n M E D F ⊆ Finset.Icc 1 M ∧ Avoids (greedyLeaf n M E D F) n ∧
      (greedyLeaf n M E D F).card = intervalMaximumSize M n := by
  have hlower := repetitionMaximum_add_slots_le hM hE
  by_cases hhalf : n / 2 ≤ M
  · have hME : n - E - 1 = M := by omega
    obtain ⟨hsub, hav, hcard, heq⟩ := greedy_pairs (by omega : 2 * E + 1 ≤ n)
      (show A ⊆ Finset.Icc 1 (n - E - 1) by rwa [hME]) ha
    rw [hME] at hsub
    let T := (Finset.Ioc E (n / 2)).filter (fun y => y ∈ A ∨ n - y ∈ A)
    have hT : T ⊆ Finset.Ioc E (min M (n / 2)) := by
      rw [min_eq_right hhalf]
      exact Finset.filter_subset _ _
    obtain ⟨F, hF, hd, he⟩ := greedy_leaf_of_parts (n := n) (d := d) hD hprefix hT
      (by unfold T; omega)
    refine ⟨F, hF, hd, ?_⟩
    rw [he]
    exact ⟨hsub, hav, heq.symm.trans hmax⟩
  · have he : E = M := by omega
    rw [he, Finset.inter_eq_left.mpr hA] at hprefix
    obtain ⟨F, hF, hd, heq⟩ := greedy_leaf_of_parts (n := n) (M := M) (d := d) hD hprefix
      (Finset.empty_subset _) (by omega)
    refine ⟨F, hF, hd, ?_⟩
    rw [heq]
    simpa [greedyPairs, greedyList] using And.intro hA (And.intro ha hmax)

/-- Enumerate deletion sets of size at most d in each container. The
reachability test rejects any greedy completion containing a sum n. -/
def greedySearch (n M d : ℕ) (family : Finset (Finset ℕ)) : ℕ :=
  let E := min M (n - M - 1)
  let P := Finset.Ioc E (min M (n / 2))
  family.sup fun D =>
    (Finset.range (d + 1)).sup fun j =>
      ((D ∪ P).powersetCard j).sup fun F =>
        let C := greedyLeaf n M E D F
        if n ∈ pairReachable n C then 0 else C.card

/-- Any family covering the avoiding prefixes suffices, provided each
container exceeds the repetition maximum by at most d. -/
theorem greedy_search_eq {n M E d : ℕ} {family : Finset (Finset ℕ)}
    (hM : M < n) (hE : E = min M (n - M - 1))
    (hcover : ∀ B ⊆ Finset.Icc 1 E, Avoids B n → ∃ D ∈ family, B ⊆ D)
    (hsize : ∀ D ∈ family, D ⊆ Finset.Icc 1 E ∧ D.card ≤ repetitionMaximum E n + d) :
    greedySearch n M d family = intervalMaximumSize M n := by
  unfold greedySearch
  rw [← hE]
  apply le_antisymm
  · refine Finset.sup_le fun D hD => Finset.sup_le fun j _ => Finset.sup_le fun F _ => ?_
    have hsub := (greedy_pairs_size_cutoff (B := D \ F)
      (T := Finset.Ioc E (min M (n / 2)) \ F) hM hE
      (Finset.sdiff_subset.trans (hsize D hD).1) Finset.sdiff_subset).1
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i h
      simp only [mem_pairReachable, le_refl, true_and, not_not] at h
      exact le_intervalMaximumSize hsub h
  · obtain ⟨A, hA, ha, hmax⟩ := exists_intervalMaximumSize_avoider M n (by omega)
    have havoid : Avoids (A ∩ Finset.Icc 1 E) n := fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
    obtain ⟨D, hD, hprefix⟩ := hcover _ Finset.inter_subset_right havoid
    obtain ⟨hsub, hbound⟩ := hsize D hD
    obtain ⟨F, hF, hd, _, hav, hcard⟩ :=
      greedy_container_optimal hM hE hsub hbound hA ha hmax hprefix
    refine Finset.le_sup_of_le hD (Finset.le_sup_of_le (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hd)) (Finset.le_sup_of_le (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) ?_))
    simp [mem_pairReachable, hav, hcard]

/-- It suffices to exhibit a repetition-avoiding subset of each container
that omits at most d of its elements. -/
theorem greedy_search_eq_of_closure {n M E d : ℕ} {family : Finset (Finset ℕ)}
    (hM : M < n) (hE : E = min M (n - M - 1))
    (hcover : ∀ B ⊆ Finset.Icc 1 E, Avoids B n → ∃ D ∈ family, B ⊆ D)
    (hsize : ∀ D ∈ family, D ⊆ Finset.Icc 1 E ∧
      ∃ R ⊆ D, n ∉ AddSubmonoid.closure (R : Set ℕ) ∧ D.card - R.card ≤ d) :
    greedySearch n M d family = intervalMaximumSize M n := by
  classical
  apply greedy_search_eq hM hE hcover
  intro D hD
  obtain ⟨hsub, R, hR, hn, hbound⟩ := hsize D hD
  have hcard : R.card ≤ repetitionMaximum E n :=
    Finset.le_sup (s := ((Finset.Icc 1 E).powerset.filter
      (fun A : Finset ℕ => n ∉ AddSubmonoid.closure (A : Set ℕ)))) (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hR.trans hsub), hn⟩)
  exact ⟨hsub, by omega⟩

/-- Uniformly in the endpoint, a cover with excess ε n over the distinct
prefix maximum needs at most 2 ε n deletions for all sufficiently large n. -/
theorem greedy_search_eq_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ M : ℕ, M < n →
      let E := min M (n - M - 1)
      ∀ family : Finset (Finset ℕ),
        (∀ B ⊆ Finset.Icc 1 E, Avoids B n → ∃ D ∈ family, B ⊆ D) →
        (∀ D ∈ family, D ⊆ Finset.Icc 1 E ∧
          (D.card : ℝ) ≤ (intervalMaximumSize E n : ℝ) + ε * n) →
        greedySearch n M ⌊2 * ε * n⌋₊ family = intervalMaximumSize M n := by
  obtain ⟨N, _, hN⟩ := intervalMaximumSize_le_repetitionMaximum_eventually ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro M hM E family hcover hsize
  apply greedy_search_eq hM (show E = min M (n - M - 1) from rfl) hcover
  intro D hD
  obtain ⟨hsub, hd⟩ := hsize D hD
  refine ⟨hsub, ?_⟩
  by_cases hle : repetitionMaximum E n ≤ D.card
  · have hbound : D.card - repetitionMaximum E n ≤ ⌊2 * ε * n⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hle]
      linarith [hN n hn E (by omega)]
    omega
  · omega

end Erdos361.Reciprocal
