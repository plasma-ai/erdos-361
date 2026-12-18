module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.SevenRampExact
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The square-root correction on the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Clearing the common denominator fourteen bounds the rounding
loss in all three summands and in the reflected outer pairs. -/
private theorem seven_ramp_linear {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24)
    {n X : ℕ} (hd : 30 ∣ n) (hn : 48 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    |((sevenMoreCount X n + 2 : ℕ) : ℝ) - (3 * s / 7 - 1 / 14) * n| ≤ 3 ∧
    |((n / 2 - X + sevenMoreCount X n + 1 : ℕ) : ℝ) - (3 / 7 - 4 * s / 7) * n| ≤ 3 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : n ≤ 3 * X := by
    exact_mod_cast (show (n : ℝ) ≤ 3 * X by
      linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)])
  have h₂ : 2 * X ≤ n := by
    exact_mod_cast (show 2 * (X : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
  let L := sevenMoreCount X n + 2
  let H := n / 2 - X + sevenMoreCount X n + 1
  have hL : 6 * (X : ℝ) ≤ 14 * L + n + 8 ∧ 14 * (L : ℝ) + n ≤ 6 * X + 28 := by
    exact_mod_cast (show 6 * X ≤ 14 * L + n + 8 ∧ 14 * L + n ≤ 6 * X + 28 by
      unfold L sevenMoreCount
      omega)
  have hH : 6 * (n : ℝ) ≤ 14 * H + 8 * X + 22 ∧ 14 * (H : ℝ) + 8 * X ≤ 6 * n + 14 := by
    exact_mod_cast (show 6 * n ≤ 14 * H + 8 * X + 22 ∧ 14 * H + 8 * X ≤ 6 * n + 14 by
      unfold H sevenMoreCount
      omega)
  constructor
  · exact abs_le.mpr ⟨by linarith only [hlo, hL.1], by linarith only [hhi, hL.2]⟩
  · exact abs_le.mpr ⟨by linarith only [hhi, hH.1], by linarith only [hlo, hH.2]⟩

/-- Both columns have bounded error from a single linear term. -/
theorem square_root_seven_ramp {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24) :
    SquareRootBound s (fun n => 30 ∣ n ∧ ¬ 7 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 30 ∣ n ∧ ¬ 7 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{3 * s / 7 - 1 / 14}, 3, ?_⟩
    filter_upwards [seven_ramp_real hl hu, eventually_ge_atTop 48] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨3 * s / 7 - 1 / 14, by simp, ?_⟩
    rw [(h hd h7).1]
    exact (seven_ramp_linear hl hu hd hn (Shared.abs_floor_sub_le (by linarith) n)).1
  · refine ⟨{3 / 7 - 4 * s / 7}, 3, ?_⟩
    filter_upwards [seven_ramp_real hl hu, eventually_ge_atTop 48] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨3 / 7 - 4 * s / 7, by simp, ?_⟩
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    rw [(h hd h7).2]
    exact (seven_ramp_linear hl hu hd hn hN).2

end Erdos361.Reciprocal
