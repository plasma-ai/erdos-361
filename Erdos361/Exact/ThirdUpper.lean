module

public import Erdos361.Exact.ThirdMiddle
import Erdos361.Exact.ThirdGap
import Mathlib.Data.Finset.Max

/-!
# The finite count above two thirds on multiples of six

Shift the terms below five twelfths by the largest small term. The gap
at five twelfths separates them from all other lower endpoints of pairs.
Thus the upper terms can be charged to distinct complementary pairs.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Shifted and unshifted pair indices are disjoint. -/
private theorem third_top {A T : Finset ℕ} {n M N x : ℕ}
    (hn : 6 ∣ n) (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 13 * n ≤ 40 * N) (hr : 3 * N ≤ n) (ha : Avoids A n)
    (hx : x = 0 ∨ x ∈ A) (hsmall : 100 * x ≤ 3 * n)
    (hT : T ⊆ A) (hbound : ∀ y ∈ T, N - x < y ∧ y ≤ M ∧ y ≠ n / 2)
    (hgap : ∀ y ∈ A, y < 5 * (n / 12) ∨ 5 * (n / 12) + 3 * (n / 100) + 3 < y) :
    T.card + N + 1 ≤ n / 2 := by
  let slot (y : ℕ) :=
    if y < 5 * (n / 12) then y + x else if y < n / 2 then y else n - y
  have hsep (y : ℕ) (hy : y ∈ T) :
      (y < 5 * (n / 12) ∧ slot y = y + x) ∨
      (5 * (n / 12) + x < y ∧ y < n / 2 ∧ slot y = y) ∨
      (n / 2 < y ∧ slot y = n - y) := by
    have hb := hbound y hy
    rcases hgap y (hT hy) with h | h
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · rw [show slot y = (if y < n / 2 then y else n - y) by
        unfold slot
        rw [ite_eq_right (by omega : ¬ y < 5 * (n / 12))]]
      split <;> omega
  have hmaps : Set.MapsTo slot T (Finset.Ioo N (n / 2)) := by
    intro y hy
    have hb := hbound y hy
    change slot y ∈ Finset.Ioo _ _
    rw [Finset.mem_Ioo]
    rcases hsep y hy with h | h | h <;> omega
  have hpair (y z : ℕ) (hy : y ∈ T) (hz : z ∈ T)
      (hne : y ≠ z) (hs : y + z = n) : False := by
    apply ha {y, z} (Finset.mem_powerset.mpr
      (Finset.insert_subset (hT hy) (Finset.singleton_subset_iff.mpr (hT hz))))
    rwa [Finset.sum_pair hne]
  have hcross (y z : ℕ) (hy : y ∈ T) (hz : z ∈ T)
      (hy' : y < 5 * (n / 12)) (hz' : n / 2 < z) (he : y + x = n - z) : False := by
    have hb := hbound y hy
    have hb' := hbound z hz
    rcases hx with h | h
    · exact hpair y z hy hz (by omega) (by omega)
    · apply ha (insert x {y, z}) (Finset.mem_powerset.mpr
        (Finset.insert_subset h (Finset.insert_subset (hT hy)
          (Finset.singleton_subset_iff.mpr (hT hz)))))
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega : y ≠ z)]
      omega
  have hinj : (T : Set ℕ).InjOn slot := by
    intro y hy z hz he
    have hb := hbound y hy
    have hb' := hbound z hz
    rcases hsep y hy with h | h | h <;> rcases hsep z hz with h' | h' | h' <;> try omega
    · exact (hcross y z hy hz h.1 h'.1 (by omega)).elim
    · exact (hpair y z hy hz (by omega) (by omega)).elim
    · exact (hcross z y hz hy h'.1 h.1 (by omega)).elim
    · exact (hpair y z hy hz (by omega) (by omega)).elim
  have h := Finset.card_le_card_of_injOn slot hmaps hinj
  rw [Nat.card_Ioo] at h
  omega

/-- A dense prefix supplies a finite upper bound at the reflected endpoint. -/
theorem third_upper {n M N : ℕ} {A : Finset ℕ} (hn : 6 ∣ n)
    (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 13 * n ≤ 40 * N) (hr : 3 * N ≤ n) (hA : A ⊆ Finset.Icc 1 M)
    (ha : Avoids A n) (hh : 100000 * (Finset.Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ n / 4 + 1 := by
  classical
  obtain ⟨hlo, hgap⟩ := third_gap_estimates hnpos hl hr ha hh
  let E := A.filter (fun y => 100 * y ≤ 3 * n)
  let D := A.filter (fun y => ¬ 100 * y ≤ 3 * n)
  have hsplit : E.card + D.card = A.card := A.card_filter_add_card_filter_not _
  have hDA : D ⊆ A := Finset.filter_subset _ _
  obtain ⟨x, hx, hsmall, he⟩ : ∃ x, (x = 0 ∨ x ∈ A) ∧ 100 * x ≤ 3 * n ∧ E.card ≤ x := by
    by_cases h : E.Nonempty
    · have hx := Finset.mem_filter.mp (Finset.max'_mem E h)
      refine ⟨E.max' h, Or.inr hx.1, hx.2, ?_⟩
      have hsub : E ⊆ Finset.Icc 1 (E.max' h) := fun y hy =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hy).1)).1,
          Finset.le_max' _ y hy⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    · exact ⟨0, Or.inl rfl, by omega, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  let V := N - x
  let C := D.filter (· ≤ V)
  let T := D.filter (fun y => ¬ y ≤ V)
  have hsplit' : C.card + T.card = D.card := D.card_filter_add_card_filter_not _
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hDA
  have hTA : T ⊆ A := (Finset.filter_subset _ _).trans hDA
  have hcv : C ⊆ Finset.Icc 1 V := fun y hy =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (hCA hy))).1, (Finset.mem_filter.mp hy).2⟩
  have hmiddle := third_middle hn (by omega) (by unfold V; omega) (by unfold V; omega)
    ha hCA hcv (fun y hy => (hlo y (hCA hy)).resolve_left
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2)
  have hbound (y : ℕ) (hy : y ∈ T.erase (n / 2)) : N - x < y ∧ y ≤ M ∧ y ≠ n / 2 := by
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hy
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp ht).2, (Finset.mem_Icc.mp (hA (hTA ht))).2, hne⟩
  have htop := third_top hn hnpos hN hM hl hr ha hx hsmall
    ((Finset.erase_subset _ _).trans hTA) hbound hgap
  by_cases hmid : n / 2 ∈ A
  · rw [ite_eq_left hmid] at hmiddle
    have := Finset.pred_card_le_card_erase (s := T) (a := n / 2)
    unfold V at hmiddle
    omega
  · rw [ite_eq_right hmid] at hmiddle
    rw [Finset.erase_eq_of_notMem (fun h => hmid (hTA h))] at htop
    unfold V at hmiddle
    omega

end Erdos361.Reciprocal
