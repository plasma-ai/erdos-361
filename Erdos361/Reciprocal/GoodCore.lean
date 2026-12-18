module

public import Erdos361.Reciprocal.Definitions
public import Matijasevick361.Asymptotics
public import Mathlib.Combinatorics.Additive.Corner.Roth
import Matijasevick361.GoodCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos361.Reciprocal

open Erdos361Asymptotics (apPairs GoodCoreM goodcoreM_fresh_pair roth_small_nat)

/-- The elements with at least `h` pairs of distinct elements of `A` centered on them.
For a given center the smaller endpoints index pairwise disjoint pairs. -/
noncomputable def goodCore (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter fun x => h ≤ (apPairs A x).card

/-- Replace a duplicated center by two fresh endpoints, decreasing the number
of entries in excess of the size of the support. -/
private theorem sum_eq_sum_of_core_duplicates {A : Finset ℕ} {h : ℕ} (s : Multiset ℕ)
    (hlen : s.card ≤ h) (hmem : ∀ x ∈ s, x ∈ A)
    (hdup : ∀ x, 1 < s.count x → x ∈ goodCore A h) :
    ∃ S ⊆ A, S.card = s.card ∧ (∑ x ∈ S, x) = s.sum := by
  generalize hd : s.card - s.toFinset.card = excess
  induction excess using Nat.strong_induction_on generalizing s with | _ excess ih =>
  by_cases hn : s.Nodup
  · refine ⟨⟨s, hn⟩, hmem, rfl, ?_⟩
    change (s.map (fun x => x)).sum = s.sum
    rw [Multiset.map_id']
  · obtain ⟨x, hx⟩ : ∃ x, 1 < s.count x := by
      simpa only [Multiset.nodup_iff_count_le_one, not_forall, not_le] using hn
    let r := (s.erase x).erase x
    have hx₁ : x ∈ s := Multiset.count_pos.mp (by omega)
    have hx₂ : x ∈ s.erase x := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
    have hs : x ::ₘ x ::ₘ r = s := by
      dsimp only [r]
      rw [Multiset.cons_erase hx₂, Multiset.cons_erase hx₁]
    have hcard : r.card + 2 = s.card := by
      rw [← hs, Multiset.card_cons, Multiset.card_cons]
    have hr : r.toFinset.card + 1 ≤ h := by
      have := r.toFinset_card_le
      omega
    have hcore : GoodCoreM A (goodCore A h) h :=
      ⟨Finset.filter_subset _ _, fun _ hy => (Finset.mem_filter.mp hy).2⟩
    obtain ⟨u, huA, hvA, hux, hur, hvr⟩ :=
      goodcoreM_fresh_pair A (goodCore A h) h hcore (hdup x hx) r.toFinset hr
    let v := 2 * x - u
    let t := u ::ₘ v ::ₘ r
    change v ∉ r.toFinset at hvr
    have hur' : u ∉ r := fun hu => hur (Multiset.mem_toFinset.mpr hu)
    have hvr' : v ∉ r := fun hv => hvr (Multiset.mem_toFinset.mpr hv)
    have huv : u ≠ v := by dsimp [v]; omega
    have htcard : t.card = s.card := by
      dsimp only [t]
      rw [Multiset.card_cons, Multiset.card_cons]
      omega
    have htsum : t.sum = s.sum := by
      dsimp only [t]
      rw [← hs, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons]
      dsimp [v]
      omega
    have hsSupp : s.toFinset.card ≤ r.toFinset.card + 1 := by
      rw [← hs, Multiset.toFinset_cons, Multiset.toFinset_cons, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    have htSupp : t.toFinset.card = r.toFinset.card + 2 := by
      have hu' : u ∉ insert v r.toFinset := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨huv, hur⟩
      dsimp only [t]
      rw [Multiset.toFinset_cons, Multiset.toFinset_cons,
        Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hvr]
    have hsmall : t.card - t.toFinset.card < excess := by
      have := t.toFinset_card_le
      omega
    have hrs : r ≤ s := (Multiset.erase_le _ _).trans (Multiset.erase_le _ _)
    have htmem : ∀ y ∈ t, y ∈ A := by
      intro y hy
      rcases (by simpa only [t, Multiset.mem_cons] using hy : y = u ∨ y = v ∨ y ∈ r)
        with rfl | rfl | hy
      · exact huA
      · exact hvA
      · exact hmem y (Multiset.mem_of_le hrs hy)
    have htdup : ∀ y, 1 < t.count y → y ∈ goodCore A h := by
      intro y hy
      by_cases hyu : y = u
      · subst y
        simp [t, huv, hur'] at hy
      by_cases hyv : y = v
      · subst y
        simp [t, huv.symm, hvr'] at hy
      · dsimp only [t] at hy
        rw [Multiset.count_cons_of_ne hyu, Multiset.count_cons_of_ne hyv] at hy
        exact hdup y (hy.trans_le (Multiset.count_le_of_le y hrs))
    have htlen : t.card ≤ h := htcard.le.trans hlen
    obtain ⟨S, hS, hScard, hSsum⟩ := ih _ hsmall t htlen htmem htdup rfl
    exact ⟨S, hS, hScard.trans htcard, hSsum.trans htsum⟩

/-- Bounded-length sums of core elements can be realized by distinct elements of `A`.
This is the distinctification step of Alon's proof of Proposition 2.5 of
*Subset sums*, in the form of Matijasevick's Lemma 2.2(a) (arXiv:2611.17205). -/
theorem sum_eq_sum_of_goodCore {A : Finset ℕ} {h : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ h) (hmem : ∀ x ∈ xs, x ∈ goodCore A h) :
    ∃ S ⊆ A, S.card = xs.length ∧ (∑ x ∈ S, x) = xs.sum := by
  apply sum_eq_sum_of_core_duplicates (xs : Multiset ℕ) hlen
  · exact fun x hx => Finset.mem_of_mem_filter _ (hmem x hx)
  · intro x hx
    have hx' : x ∈ (xs : Multiset ℕ) := Multiset.count_pos.mp (by omega)
    exact hmem x hx'

/-- Choosing the least remaining center costs at most `h` vertices, including
all the possible larger endpoints of progressions centered there. -/
private theorem exists_separated_badCenters {A T : Finset ℕ} {h : ℕ}
    (hT : T ⊆ A \ goodCore A h) :
    ∃ R ⊆ T, T.card ≤ h * R.card ∧
      ∀ x ∈ R, ∀ y ∈ R, ∀ u ∈ A, u < x → 2 * x - u ≠ y := by
  induction T using Finset.strongInductionOn with | _ T ih =>
  by_cases hne : T.Nonempty
  · let x := T.min' hne
    have hx : x ∈ T := T.min'_mem hne
    let starts := apPairs A x
    let ends := starts.image fun u => 2 * x - u
    let removed := insert x ends
    let T' := T \ removed
    have hxA := (Finset.mem_sdiff.mp (hT hx)).1
    have hbad := (Finset.mem_sdiff.mp (hT hx)).2
    have hstarts : starts.card < h :=
      Nat.lt_of_not_ge fun hgood => hbad (Finset.mem_filter.mpr ⟨hxA, hgood⟩)
    have hremoved : removed.card ≤ h := by
      have hends : ends.card ≤ starts.card := Finset.card_image_le
      have hcard : removed.card ≤ ends.card + 1 := Finset.card_insert_le _ _
      omega
    have hT'T : T' ⊆ T := Finset.sdiff_subset
    have hxT' : x ∉ T' := by simp [T', removed]
    have hlt : T' ⊂ T := (Finset.ssubset_iff_of_subset hT'T).mpr ⟨x, hx, hxT'⟩
    obtain ⟨R, hR, hcard, hsep⟩ := ih T' hlt (hT'T.trans hT)
    have hxR : x ∉ R := fun hxR => hxT' (hR hxR)
    refine ⟨insert x R, Finset.insert_subset hx (hR.trans hT'T), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxR, Nat.mul_succ]
      have hTcard : T.card ≤ T'.card + removed.card := Finset.card_le_card_sdiff_add_card
      omega
    · intro a ha b hb u hu hua hab
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · omega
        · have hbT' := Finset.mem_sdiff.mp (hR hb)
          have hbA : b ∈ A := (Finset.mem_sdiff.mp (hT (hT'T (hR hb)))).1
          have hbEnds : b ∈ ends := Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨hu, hua, hab.symm ▸ hbA⟩, hab⟩
          exact hbT'.2 (Finset.mem_insert_of_mem hbEnds)
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · have hxa : x ≤ a := T.min'_le a (hT'T (hR ha))
          omega
        · exact hsep a ha b hb u hu hua hab
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

/-- A fixed-`h` deletion bound via a deterministic selection of progression-free
bad centers. -/
theorem badCenters_card_le {A : Finset ℕ} {h M : ℕ} (hA : A ⊆ Finset.range M) :
    ((A \ goodCore A h).card : ℝ) ≤ (h : ℝ) * rothNumberNat M := by
  obtain ⟨R, hR, hcard, hsep⟩ := exists_separated_badCenters (Finset.Subset.rfl :
    A \ goodCore A h ⊆ A \ goodCore A h)
  have hRA : R ⊆ A := hR.trans Finset.sdiff_subset
  have hfree : ThreeAPFree (R : Set ℕ) := by
    rw [threeAPFree_iff_eq_right]
    intro u hu x hx v hv heq
    by_contra huv
    rcases lt_or_gt_of_ne huv with huv | hvu
    · exact hsep x hx v hv u (hRA hu) (by omega) (by omega)
    · exact hsep x hx u hu v (hRA hv) (by omega) (by omega)
  have hRcard : R.card ≤ rothNumberNat M :=
    hfree.le_rothNumberNat R (fun x hx => Finset.mem_range.mp (hA (hRA hx))) rfl
  exact_mod_cast hcard.trans (Nat.mul_le_mul_left h hRcard)

/-- For fixed `h`, the good core loses at most `η * n` elements for all sufficiently
large `n`, uniformly over the ambient endpoint `E ≤ n`. -/
theorem exists_good_core (h : ℕ) (η : ℚ) (hh : 0 < h) (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ E ≤ n, ∀ A ⊆ Finset.Icc 1 E,
      ∃ G ⊆ A, (A.card : ℚ) ≤ (G.card : ℚ) + η * n ∧
        ∀ xs : List ℕ, xs.length ≤ h → (∀ x ∈ xs, x ∈ G) →
          ∃ S ⊆ A, S.card = xs.length ∧ (∑ x ∈ S, x) = xs.sum := by
  classical
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨M, hM⟩ := roth_small_nat h (2 * (η : ℝ)) (by positivity)
  refine ⟨max h M, hh.trans_le (le_max_left _ _), ?_⟩
  intro n hn E hE A hA
  let G := goodCore A h
  have hGA : G ⊆ A := Finset.filter_subset _ _
  have hAn : A ⊆ Finset.range (n + 1) := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp (hA hx)).2.trans hE))
  have hloss : ((A \ G).card : ℝ) ≤ (η : ℝ) * n := calc
    _ ≤ (h : ℝ) * rothNumberNat (n + 1) := badCenters_card_le hAn
    _ ≤ (2 * (η : ℝ) / 2) * n := hM n ((le_max_right _ _).trans hn)
    _ = (η : ℝ) * n := by rw [mul_div_cancel_left₀ _ two_ne_zero]
  have hcard : (A \ G).card + G.card = A.card := Finset.card_sdiff_add_card_eq_card hGA
  have hcount : (A.card : ℝ) ≤ G.card + (η : ℝ) * n := by
    have hcast : ((A \ G).card : ℝ) + G.card = A.card := by exact_mod_cast hcard
    linarith
  refine ⟨G, hGA, ?_, fun xs hlen hmem => sum_eq_sum_of_goodCore hlen hmem⟩
  exact_mod_cast hcount

end Erdos361.Reciprocal
