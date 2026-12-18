module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.SevenEarlyExact
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The square-root correction on the order-seven interval below eight twenty-sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Both floors in the count have denominator seven. Clearing the
denominators also accounts for the sixth and the reflected pairs. -/
private theorem seven_early_linear {s : ℝ} (hl : 31 / 120 < s) (hu : s < 8 / 27)
    {n X : ℕ} (hd : 60 ∣ n) (hn : 48 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    |((sevenCount X n + 3 : ℕ) : ℝ) - (2 * s - 1 / 6) / 7 * n| ≤ 4 ∧
    |((n / 2 - X + sevenCount X n + 1 : ℕ) : ℝ) - (10 / 21 - 5 * s / 7) * n| ≤ 3 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : n ≤ 6 * X := by
    exact_mod_cast (show (n : ℝ) ≤ 6 * X by
      linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)])
  have h₂ : 2 * X ≤ n := by
    exact_mod_cast (show 2 * (X : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
  let L := sevenCount X n + 3
  let H := n / 2 - X + sevenCount X n + 1
  have hL : 12 * (X : ℝ) ≤ 42 * L + n ∧ 42 * (L : ℝ) + n ≤ 12 * X + 126 := by
    exact_mod_cast (show 12 * X ≤ 42 * L + n ∧ 42 * L + n ≤ 12 * X + 126 by
      unfold L sevenCount
      omega)
  have hH : 20 * (n : ℝ) ≤ 42 * H + 30 * X + 30 ∧ 42 * (H : ℝ) + 30 * X ≤ 20 * n + 42 := by
    exact_mod_cast (show 20 * n ≤ 42 * H + 30 * X + 30 ∧ 42 * H + 30 * X ≤ 20 * n + 42 by
      unfold H sevenCount
      omega)
  constructor
  · exact abs_le.mpr ⟨by linarith only [hlo, hL.1], by linarith only [hhi, hL.2]⟩
  · exact abs_le.mpr ⟨by linarith only [hhi, hH.1], by linarith only [hlo, hH.2]⟩

/-- Each column differs from its linear term by a bounded amount. -/
theorem square_root_seven_early {s : ℝ} (hl : 31 / 120 < s) (hu : s < 8 / 27) :
    SquareRootBound s (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{(2 * s - 1 / 6) / 7}, 4, ?_⟩
    filter_upwards [seven_early_real hl hu, eventually_ge_atTop 48] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨(2 * s - 1 / 6) / 7, by simp, ?_⟩
    rw [(h hd h7).1]
    exact (seven_early_linear hl hu hd hn (Shared.abs_floor_sub_le (by linarith) n)).1
  · refine ⟨{10 / 21 - 5 * s / 7}, 3, ?_⟩
    filter_upwards [seven_early_real hl hu, eventually_ge_atTop 48] with n h hn
    rintro ⟨hd, h7⟩
    refine ⟨10 / 21 - 5 * s / 7, by simp, ?_⟩
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    rw [(h hd h7).2]
    exact (seven_early_linear hl hu hd hn hN).2

end Erdos361.Reciprocal
