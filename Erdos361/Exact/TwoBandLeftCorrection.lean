module

public import Erdos361.Exact.TwoBandLeftReal
public import Erdos361.Exact.SquareRootBound
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! # The square-root estimate from 79/280 through two sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two columns have bounded errors from slopes s - 13/56
and 15/56, including the rounding changes at both endpoints. -/
theorem square_root_two_band_left {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7)
    (hc : TwoBandLeftControl s) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{s - 13 / 56}, 9, ?_⟩
    filter_upwards [two_band_left_real hl hu hc] with n h
    intro hd
    refine ⟨s - 13 / 56, by simp, ?_⟩
    let M := ⌊s * n⌋₊
    let X := maximumSizeReal s n
    have hM : 13 * n / 56 ≤ M := by
      have hb := Nat.floor_mono (mul_le_mul_of_nonneg_right
        (show 13 / 56 ≤ s by linarith) (Nat.cast_nonneg n))
      rw [div_mul_eq_mul_div] at hb
      rw [show ⌊(13 : ℝ) * n / 56⌋₊ = 13 * n / 56 by
        simpa using Nat.floor_div_eq_div (K := ℝ) (13 * n) 56] at hb
      exact hb
    have hb : 56 * M ≤ 56 * X + 13 * n ∧ 56 * X + 13 * n ≤ 56 * M + 504 := by
      unfold X M
      rw [(h hd).1]
      split <;> omega
    have hr : 56 * (M : ℝ) ≤ 56 * X + 13 * n ∧
        56 * (X : ℝ) + 13 * n ≤ 56 * M + 504 := by exact_mod_cast hb
    have h₁ : (M : ℝ) ≤ s * n :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
    have h₂ : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith only [hr.1, h₂], by linarith only [hr.2, h₁]⟩
  · refine ⟨{15 / 56}, 3, ?_⟩
    filter_upwards [two_band_left_real hl hu hc] with n h
    intro hd
    refine ⟨15 / 56, by simp, ?_⟩
    let X := maximumSizeReal (1 - s) n
    have hb : 15 * n ≤ 56 * X ∧ 56 * X ≤ 15 * n + 168 := by
      unfold X
      rw [(h hd).2]
      split <;> omega
    have hr : 15 * (n : ℝ) ≤ 56 * X ∧ 56 * (X : ℝ) ≤ 15 * n + 168 := by exact_mod_cast hb
    exact abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

end Erdos361.Reciprocal
