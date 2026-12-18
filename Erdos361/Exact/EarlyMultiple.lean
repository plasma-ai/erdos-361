module

public import Erdos361.Exact.FirstPlateauExact
public import Erdos361.Exact.TwoBandLeft
public import Erdos361.Exact.ThirdRange
import Mathlib.Tactic.Linarith

/-! # Both columns below eight twenty-sevenths on multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The reflected count has an extra site at 79/280 on multiples of
eight. At two sevenths the short column uses the untruncated band. -/
noncomputable def earlyMultipleCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s < 79 / 280 then
    (n / 20 + 4, n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + n / 20 + 1)
  else if s ≤ 2 / 7 then
    (⌊s * n⌋₊ - 13 * n / 56 + (if s = 2 / 7 then 4 else 8),
      (15 * n + 55) / 56 + (if s = 79 / 280 ∧ 8 ∣ n then 2 else 1))
  else thirdRangeCounts s n

theorem early_multiple {s : ℝ} (hl : 1 / 4 < s) (hu : s < 8 / 27) :
    ∀ᶠ n in atTop, 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = earlyMultipleCounts s n := by
  rcases lt_or_ge s (79 / 280) with h | h
  · filter_upwards [first_plateau_real hl h] with n hc hd
    rw [earlyMultipleCounts, ite_eq_left h]
    exact Prod.ext (hc hd).1 (hc hd).2
  rcases le_or_gt s (2 / 7) with ht | ht
  · filter_upwards [two_band_left_real h ht (two_band_left_control h ht)] with n hc hd
    rw [earlyMultipleCounts, ite_eq_right h.not_gt, ite_eq_left ht]
    exact Prod.ext (hc hd).1 (hc hd).2
  filter_upwards [third_range ht (by linarith)] with n hc hd
  rw [earlyMultipleCounts, ite_eq_right h.not_gt, ite_eq_right ht.not_ge]
  exact hc (Or.inr hd)

theorem square_root_early_multiple {s : ℝ} (hl : 1 / 4 < s) (hu : s < 8 / 27) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  rcases lt_or_ge s (79 / 280) with h | h
  · exact square_root_first_plateau hl h
  rcases le_or_gt s (2 / 7) with ht | ht
  · exact square_root_two_band_left h ht (two_band_left_control h ht)
  simpa only [hu.not_ge, false_or] using square_root_third_range ht (by linarith)

end Erdos361.Reciprocal
