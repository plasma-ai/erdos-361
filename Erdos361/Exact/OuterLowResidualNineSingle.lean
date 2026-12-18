module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The single row above the trim in bands eight and nine

The diverging quotient bounds the row by the minimum times its
density. For a bounded quotient the shorter terminal strip suffices.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem outer_low_single {k : ℕ} {a c b : ℝ} {P L mass : ℕ → ℝ}
    (ha : 0 < a) (hl : a ≤ bandJoin k) (hu : bandJoin k < 2 * a)
    (hm : ScalarRowModel k a P L (1 / k) 1 mass ∨ ScalarRowModel k a P L c c mass)
    (hd : a * (1 / k) ≤ b) (hf : (bandJoin k - a) * c ≤ b) :
    (∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i) ≤ b := by
  have hrow : ⌊bandJoin k / a⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg (ha.le.trans hl) ha.le), le_div_iff₀ ha, div_lt_iff₀ ha]
    norm_num
    constructor <;> linarith
  rw [hrow, Finset.sum_range_one]
  rcases hm with hm | hm
  · have h := hm.2 (by rw [hrow]; decide)
    rw [hrow, Nat.sub_self] at h
    exact h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans hd))
  · have h := hm.2 (by rw [hrow]; decide)
    rw [hrow, Nat.sub_self, Nat.cast_one, one_mul] at h
    exact h.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hf))

/-- Strict gap above the trim of band eight. -/
theorem outer_low_eight_single {a : ℝ} {P L mass : ℕ → ℝ}
    (ha : 7 / 90 ≤ a) (ha' : a ≤ 79 / 1000)
    (hm : ScalarRowModel 8 a P L (1 / 8) 1 mass ∨ ScalarRowModel 8 a P L (7 / 50) (7 / 50) mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 8 / a⌋₊, mass i) ≤ bandBaseline 8 - 1 / 10 ^ 12 := by
  refine outer_low_single ?_ ?_ ?_ hm ?_ ?_ <;>
    norm_num [bandJoin, bandBaseline] <;> linarith

/-- Strict gap above the trim of band nine. -/
theorem outer_low_nine_single {a : ℝ} {P L mass : ℕ → ℝ}
    (ha : 7 / 110 ≤ a) (ha' : a ≤ 65 / 1000)
    (hm : ScalarRowModel 9 a P L (1 / 9) 1 mass ∨ ScalarRowModel 9 a P L (6 / 47) (6 / 47) mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 9 / a⌋₊, mass i) ≤ bandBaseline 9 - 1 / 10 ^ 12 := by
  refine outer_low_single ?_ ?_ ?_ hm ?_ ?_ <;>
    norm_num [bandJoin, bandBaseline] <;> linarith

end Erdos361.Reciprocal
