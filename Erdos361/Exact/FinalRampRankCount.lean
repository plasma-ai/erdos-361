module

public import Erdos361.Exact.FinalRampRankPartition
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Counting the active classes at the last two switches

A set at least as large as the strict ramp needs three members
in each active class. This suffices for the two free ranks after
at most two terms have been fixed.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem final_ramp_total {A : Finset ℕ} {p v M m : ℕ}
    (hp : p = 11 ∨ p = 13) (hv : Nat.Coprime p v)
    (hhi : M + v / 1000 < (m + 1) * v) (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j < p → y ≡ j * v [MOD p] → j * v ≤ y + v / 1000) :
    (A.card : ℤ) ≤ finalRampCount p m M ((p - 1) * v) +
      ∑ i ∈ Finset.range m, finalRampExcess A p v M (i + 1) := by
  have hp' : 0 < p := by omega
  have hsub : A ⊆ (Finset.range (m + 1)).biUnion (finalRampClass A p v) := by
    intro x hx
    have hd : Nat.gcd v p ∣ x := by rw [hv.symm.gcd_eq_one]; exact one_dvd _
    obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd hp' hd
    have hm : x ≡ j % p * v [MOD p] :=
      hj.symm.trans ((Nat.mod_modEq j p).mul_right v).symm
    have hjm : j % p < m + 1 := by
      by_contra! h
      have := Nat.mul_le_mul_right v h
      have := hedge x hx _ (Nat.mod_lt j hp') hm
      have := (Finset.mem_Icc.mp (hA hx)).2
      omega
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hjm, Finset.mem_filter.mpr ⟨hx, hm⟩⟩
  have hcount := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_range_succ'] at hcount
  have hz : (finalRampClass A p v 0).card ≤ M / p := by
    by_contra! h
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ :=
      final_ramp_rank (j := 0) hp hA (by simp) (lt_of_le_of_lt (Nat.zero_le _) h)
    have hx1 := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).1
    simp only [zero_mul, finalRampExcess, Nat.sub_zero] at ha
    rcases hp with rfl | rfl <;> omega
  unfold finalRampCount finalRampExcess
  rw [Nat.mul_div_cancel_left v (by omega : 0 < p - 1), Finset.sum_range_succ',
    zero_mul, Nat.sub_zero, Finset.sum_sub_distrib, Nat.cast_add, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

private theorem final_ramp_active {A : Finset ℕ} {p v M m : ℕ}
    (hp : p = 11 ∨ p = 13) (hv : 100000 ≤ v) (hm : m ≤ 6)
    (hlo : m * v + v / 100 ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j < p → y ≡ j * v [MOD p] → j * v ≤ y + v / 1000)
    (hs : 0 ≤ ∑ i ∈ Finset.range m, finalRampExcess A p v M (i + 1))
    (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : 3 ≤ (finalRampClass A p v j).card := by
  let e := fun i => finalRampExcess A p v M (i + 1)
  let C := v / 10000 + 1
  have hcap (i : ℕ) (hi : i ∈ Finset.range m) : e i ≤ C := by
    have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
    have hM := Nat.mul_le_mul_right v hi'
    unfold e C
    by_cases h : 0 < (finalRampClass A p v (i + 1)).card
    · obtain ⟨x, a, hx, _, _, hxa, ha⟩ := final_ramp_rank hp hA (by omega) h
      obtain ⟨hxA, hmod⟩ := Finset.mem_filter.mp hx
      have := hedge x hxA (i + 1) (by omega) hmod
      rcases hp with rfl | rfl <;> omega
    · unfold finalRampExcess
      rcases hp with rfl | rfl <;> omega
  have hj' : j - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsum := Finset.add_sum_erase (Finset.range m) e hj'
  have hrest := Finset.sum_le_card_nsmul ((Finset.range m).erase (j - 1)) e (C : ℤ)
    (fun i hi => hcap i (Finset.mem_of_mem_erase hi))
  rw [Finset.card_erase_of_mem hj', Finset.card_range, nsmul_eq_mul] at hrest
  change (∑ x ∈ (Finset.range m).erase (j - 1), e x) ≤ (↑(m - 1) : ℤ) * C at hrest
  have hc : (↑(m - 1) : ℤ) * C ≤ 5 * (C : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  change 0 ≤ ∑ i ∈ Finset.range m, e i at hs
  have hlow : -(5 * (C : ℤ)) ≤ e (j - 1) := by omega
  unfold e finalRampExcess C at hlow
  rw [Nat.sub_add_cancel hj] at hlow
  have := Nat.mul_le_mul_right v hjm
  rcases hp with rfl | rfl <;> omega

/-- Any upper bound for the sum of feasible excesses bounds the gain
over the strict progressions. -/
theorem final_ramp_count {A : Finset ℕ} {p v M m g : ℕ}
    (hp : p = 11 ∨ p = 13) (hd : ¬ p ∣ (p - 1) * v) (hv : 100000 ≤ v) (hm : m ≤ 6)
    (hlo : m * v + v / 100 ≤ M) (hhi : M + v / 1000 < (m + 1) * v)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A ((p - 1) * v))
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j < p → y ≡ j * v [MOD p] → j * v ≤ y + v / 1000)
    (hgain : ∀ e, FinalRampFeasible (p - 1) m e → (∑ i ∈ Finset.range m, e (i + 1)) ≤ g) :
    A.card ≤ finalRampCount p m M ((p - 1) * v) + g := by
  have hprime : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have hcop := hprime.coprime_iff_not_dvd.mpr (show ¬ p ∣ v from
    fun h => hd (dvd_mul_of_dvd_right h _))
  have ht := final_ramp_total hp hcop hhi hA hedge
  by_contra! h
  have hc := final_ramp_active hp hv hm hlo hA hedge (by omega)
  have hf := final_ramp_feasible hp hcop (by omega) hlo hA ha hedge hc
  have := hgain _ hf
  omega

end Erdos361.Reciprocal
