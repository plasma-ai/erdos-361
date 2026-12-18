module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.HalfCorrection
import Erdos361.Exact.ResidueCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Both terms near one half, including the order-seven transition -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At and above one half the triangular correction disappears.
Below one half this row has k = 2. -/
private theorem half_row {c : ℝ} (hc : 1 / 3 < c) (n : ℕ)
    (h : |(maximumSizeReal c n : ℝ) -
      ((min c (1 / 2) - 1 / 3) * n + Real.sqrt (2 * ((1 - 2 * c) * n)))| ≤ 10) :
    |(maximumSizeReal c n : ℝ) - 1 / 6 * n| ≤ 10 ∨
      (c < 1 / 2 ∧ |(maximumSizeReal c n : ℝ) -
        (intervalSlope c * n + intervalRoot c n)| ≤ 10) := by
  by_cases hl : c < 1 / 2
  · have hc' : 0 < c := by linarith
    have hk : ⌊1 / c⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hc', div_lt_iff₀ hc']
      norm_num
      constructor <;> linarith
    rw [min_eq_left hl.le] at h
    right
    refine ⟨hl, ?_⟩
    unfold intervalSlope intervalRoot
    rw [hk, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
    exact h
  · have hz : 2 * ((1 - 2 * c) * (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    rw [min_eq_right (le_of_not_gt hl), Real.sqrt_eq_zero_of_nonpos hz, add_zero,
      show (1 : ℝ) / 2 - 1 / 3 = 1 / 6 by norm_num] at h
    exact Or.inl h

/-- On multiples of thirty the larger closed interval suffices. -/
theorem square_root_half_thirty {c : ℝ} (hl : 11 / 24 ≤ c) (hu : c ≤ 13 / 24) :
    SquareRootBound c (fun n => 30 ∣ n) := by
  apply square_root_of_rows (by linarith) {1 / 6} 10
  filter_upwards [maximumSizeReal_half_middle_thirty_approx hl hu] with n hn
  intro h30
  simp only [Finset.mem_singleton, exists_eq_left]
  exact half_row (by linarith) n (hn h30)

/-- One error bound works simultaneously for all six residue classes. -/
theorem square_root_half {c : ℝ} (hl : 17 / 36 < c) (hu : c < 19 / 36) :
    SquareRootBound c (fun _ => True) := by
  classical
  let a := max (c / 3) (2 * c / 3 - 1 / 6)
  apply square_root_of_rows (by linarith) {c / 2, a, 1 / 6} 10
  filter_upwards [maximumSizeReal_half_approx hl hu,
    residue_approx (c := c) (by linarith) (by linarith)] with n h₁ h₂
  intro _
  by_cases h6 : 6 ∣ n
  · rcases half_row (by linarith : 1 / 3 < c) n (h₁ h6) with h | h
    · exact Or.inl ⟨1 / 6, by simp, h⟩
    · exact Or.inr h
  · exact Or.inl ⟨if ¬ 2 ∣ n then c / 2 else a, by split <;> simp,
      (h₂ h6).trans (by norm_num)⟩

end Erdos361.Reciprocal
