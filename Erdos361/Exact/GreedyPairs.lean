module

public import Erdos361.Exact.GreedyPairsBase
import Erdos361.Exact.GreedyPairsSlots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Canonical completions at an arbitrary upper cutoff

Suppose A avoids n. Retain its prefix through E and record which pairs
are occupied. The greedy completion avoids n and has the size of A.
Thus a search can omit all orientation choices for the occupied pairs.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At a pending index y every previously chosen upper member exceeds
n - y. A subset summing to at most n - y therefore uses only lower
members, all drawn from the original set. -/
private theorem small_subset {n y : ℕ} {A C D : Finset ℕ}
    (hy : y ≤ n / 2) (hgap : ∀ x ∈ C, x < y ∨ n < x + y)
    (hlo : ∀ x ∈ C, x ≤ n / 2 → x ∈ A) (hD : D ⊆ C) (hs : (∑ d ∈ D, d) ≤ n - y) :
    D ⊆ A := by
  intro x hx
  have h := hgap x (hD hx)
  have hxle : x ≤ ∑ d ∈ D, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
  exact hlo x (hD hx) (by omega)

/-- Any lower member chosen by the rule belongs to the original set.
The upper member would otherwise occur together with a representation
of its complement. -/
private theorem forced_lower {n y : ℕ} {A C : Finset ℕ}
    (ha : Avoids A n) (hy : y ≤ n / 2) (hslot : y ∈ A ∨ n - y ∈ A)
    (hgap : ∀ x ∈ C, x < y ∨ n < x + y) (hlo : ∀ x ∈ C, x ≤ n / 2 → x ∈ A)
    (hreach : y ∈ pairReachable n C) : y ∈ A := by
  refine hslot.resolve_right ?_
  intro hupper
  have h := (mem_pairReachable.mp hreach).2
  unfold Avoids at h
  push Not at h
  obtain ⟨D, hD, hs⟩ := h
  have hDC := Finset.mem_powerset.mp hD
  have hDA := small_subset hy hgap hlo hDC (by omega)
  have hnew : n - y ∉ D := fun hx => by have := hgap _ (hDC hx); omega
  apply ha (insert (n - y) D) (Finset.mem_powerset.mpr (Finset.insert_subset hupper hDA))
  rw [Finset.sum_insert hnew]
  omega

/-- A step preserves avoidance and inclusion of the low terms, including
the singleton at the midpoint of an even target. -/
private theorem greedy_step {n y : ℕ} {A C : Finset ℕ}
    (ha : Avoids A n) (hy : y ≤ n / 2) (hslot : y ∈ A ∨ n - y ∈ A)
    (hgap : ∀ x ∈ C, x < y ∨ n < x + y) (hlo : ∀ x ∈ C, x ≤ n / 2 → x ∈ A)
    (hc : Avoids C n) :
    let D := insert (greedyPick n C y) C
    Avoids D n ∧ ∀ x ∈ D, x ≤ n / 2 → x ∈ A := by
  let p := greedyPick n C y
  have hp : p = y ∨ p = n - y := by unfold p greedyPick; split <;> simp
  have hnew : p ∉ C := fun hx => by have := hgap p hx; omega
  constructor
  · intro D hD hs
    rw [Finset.powerset_insert] at hD
    rcases Finset.mem_union.mp hD with hD | hD
    · exact hc D hD hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hD
    have hTC := Finset.mem_powerset.mp hT
    rw [Finset.sum_insert (fun hx => hnew (hTC hx))] at hs
    by_cases hreach : y ∈ pairReachable n C
    · have hforced := forced_lower ha hy hslot hgap hlo hreach
      simp only [p, greedyPick, hreach, ↓reduceIte] at hs
      have hTA := small_subset hy hgap hlo hTC (by omega)
      apply ha (insert y T) (Finset.mem_powerset.mpr (Finset.insert_subset hforced hTA))
      rw [Finset.sum_insert (fun hx => by have := hgap _ (hTC hx); omega), hs]
    · simp only [p, greedyPick, hreach, ↓reduceIte] at hs
      exact hreach (mem_pairReachable.mpr ⟨by omega, fun h => h T hT (by omega)⟩)
  · intro x hx hxle
    rcases Finset.mem_insert.mp hx with rfl | h
    · unfold greedyPick at hxle ⊢
      split
      · rename_i h
        exact forced_lower ha hy hslot hgap hlo h
      · rename_i h
        simp only [h, ↓reduceIte] at hxle
        simpa only [show n - y = y by omega, or_self] using hslot
    · exact hlo x h hxle

private theorem greedy_list_avoids {n E : ℕ} {A B : Finset ℕ} {ys : List ℕ}
    (hE : 2 * E + 1 ≤ n) (hB : B ⊆ Finset.Icc 1 E) (hBA : B ⊆ A) (ha : Avoids A n)
    (hys : ys.Pairwise (· > ·))
    (hy : ∀ y ∈ ys, E < y ∧ y ≤ n / 2 ∧ (y ∈ A ∨ n - y ∈ A)) :
    let C := greedyList n B ys
    Avoids C n ∧ ∀ x ∈ C, x ≤ n / 2 → x ∈ A := by
  induction ys with
  | nil =>
    exact ⟨fun T hT => ha T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans hBA)),
      fun _ hx _ => hBA hx⟩
  | cons y ys ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hys
    obtain ⟨hEy, hyn, hslot⟩ := hy y (List.mem_cons_self ..)
    have htail := fun z (hz : z ∈ ys) => hy z (List.mem_cons_of_mem y hz)
    obtain ⟨_, _, hgap⟩ := greedy_list_size hE hB hEy hs
      (fun z hz => ⟨(htail z hz).1, (htail z hz).2.1, hlt z hz⟩)
    obtain ⟨hc, hlo⟩ := ih hs htail
    exact greedy_step ha hyn hslot hgap hlo hc

/-- For every avoiding set a canonical completion has the same cardinality.
The choices used to construct it depend only on the prefix and occupied indices. -/
theorem greedy_pairs {n E : ℕ} {A : Finset ℕ} (hE : 2 * E + 1 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - E - 1)) (ha : Avoids A n) :
    let B := A ∩ Finset.Icc 1 E
    let T := (Finset.Ioc E (n / 2)).filter (fun y => y ∈ A ∨ n - y ∈ A)
    let C := greedyPairs n E B T
    C ⊆ Finset.Icc 1 (n - E - 1) ∧ Avoids C n ∧ C.card = B.card + T.card ∧ A.card = C.card := by
  intro B T C
  have hB : B ⊆ Finset.Icc 1 E := Finset.inter_subset_right
  have hT : T ⊆ Finset.Ioc E (n / 2) := Finset.filter_subset _ _
  obtain ⟨hsub, hcard⟩ := greedy_pairs_size hE hB hT
  refine ⟨hsub, ?_, hcard, (occupied_pairs_card hE hA ha).symm.trans hcard.symm⟩
  unfold C greedyPairs
  rw [Finset.inter_eq_left.mpr hT]
  apply (greedy_list_avoids hE hB Finset.inter_subset_left ha T.sortedGT_sort.pairwise ?_).1
  intro y hy
  obtain ⟨hmem, hslot⟩ := Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)
  exact ⟨(Finset.mem_Ioc.mp hmem).1, (Finset.mem_Ioc.mp hmem).2, hslot⟩

private theorem greedy_list_covers (n : ℕ) (B : Finset ℕ) (ys : List ℕ) :
    let C := greedyList n B ys
    B ⊆ C ∧ ∀ y ∈ ys, y ∈ C ∨ n - y ∈ C := by
  induction ys with
  | nil => simp [greedyList]
  | cons y ys ih =>
    have hsub := Finset.subset_insert (greedyPick n (greedyList n B ys) y) (greedyList n B ys)
    refine ⟨ih.1.trans hsub, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · simp only [greedyList, greedyPick]
      split <;> simp
    · exact (ih.2 z h).imp (fun h => hsub h) (fun h => hsub h)

/-- One reachability test on the greedy completion detects exactly which
prefixes and occupied indices have an avoiding extension. -/
theorem greedy_pairs_iff {n E : ℕ} {B T : Finset ℕ} (hE : 2 * E + 1 ≤ n)
    (hB : B ⊆ Finset.Icc 1 E) (hT : T ⊆ Finset.Ioc E (n / 2)) :
    n ∉ pairReachable n (greedyPairs n E B T) ↔
      ∃ A ⊆ Finset.Icc 1 (n - E - 1), Avoids A n ∧ A ∩ Finset.Icc 1 E = B ∧
        (Finset.Ioc E (n / 2)).filter (fun y => y ∈ A ∨ n - y ∈ A) = T := by
  simp only [mem_pairReachable, le_refl, true_and, not_not]
  constructor
  · intro ha
    let C := greedyPairs n E B T
    obtain ⟨hsub, hcard⟩ := greedy_pairs_size hE hB hT
    obtain ⟨hBC, hTC⟩ : B ⊆ C ∧ ∀ y ∈ T, y ∈ C ∨ n - y ∈ C := by
      unfold C greedyPairs
      rw [Finset.inter_eq_left.mpr hT]
      simpa only [Finset.mem_sort] using greedy_list_covers n B (T.sort (· ≥ ·))
    have hb : B ⊆ C ∩ Finset.Icc 1 E := Finset.subset_inter hBC hB
    have ht : T ⊆ (Finset.Ioc E (n / 2)).filter (fun y => y ∈ C ∨ n - y ∈ C) :=
      fun {y} hy => Finset.mem_filter.mpr ⟨hT hy, hTC y hy⟩
    have hsize := occupied_pairs_card hE hsub ha
    have hble := Finset.card_le_card hb
    have htle := Finset.card_le_card ht
    refine ⟨C, hsub, ha, (Finset.eq_of_subset_of_card_le hb ?_).symm,
      (Finset.eq_of_subset_of_card_le ht ?_).symm⟩ <;> unfold C at * <;> omega
  · rintro ⟨A, hA, ha, rfl, rfl⟩
    exact (greedy_pairs hE hA ha).2.1

end Erdos361.Reciprocal
