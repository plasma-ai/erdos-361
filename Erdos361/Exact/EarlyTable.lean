module

public import Erdos361.Exact.EarlyMultiple
public import Erdos361.Exact.EarlyPlateauExact
public import Erdos361.Exact.SevenEarlyExact
public import Erdos361.Exact.SevenEarlyExactCorrection
import Erdos361.Exact.RampFiveReal
import Erdos361.Exact.ThirdCompleteCorrection
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith

/-! # Both columns between one quarter and eight twenty-sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

noncomputable def earlyCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 60 ∣ n then (thirdOuterValue s n, thirdOuterValue (1 - s) n)
  else if 420 ∣ n then earlyMultipleCounts s n
  else if s ≤ 31 / 120 then (n / 20 + 4, n / 2 - N + n / 20 + 1)
  else (sevenCount ⌊s * n⌋₊ n + 3, n / 2 - N + sevenCount N n + 1)

private theorem early_seven {s : ℝ} (hl : 1 / 4 < s) (hu : s < 8 / 27) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = earlyCounts s n := by
  rcases le_or_gt s (31 / 120) with h | h
  · filter_upwards [early_plateau_real hl h] with n hc hd h7
    simp only [earlyCounts, hd, h7, not_true_eq_false, ite_false, ite_eq_left h]
    exact Prod.ext (hc hd).1 (hc hd).2
  filter_upwards [seven_early_real h hu] with n hc hd h7
  have ht := hc hd (by omega)
  simp only [earlyCounts, hd, h7, not_true_eq_false, ite_false, ite_eq_right h.not_ge]
  exact Prod.ext ht.1 ht.2

theorem early_table {s : ℝ} (hl : 1 / 4 < s) (hu : s < 8 / 27) :
    ∀ᶠ n in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = earlyCounts s n := by
  filter_upwards [third_outer_exact hl (by linarith), early_multiple hl hu,
    early_seven hl hu] with n ho hm hs
  by_cases hd : 60 ∣ n
  · by_cases ht : 420 ∣ n
    · simpa only [earlyCounts, hd, ht, not_true_eq_false, ite_false, ite_true] using hm ht
    exact hs hd ht
  simp only [earlyCounts, ite_eq_left hd, (ho hd).1, (ho hd).2]

theorem square_root_early_table {s : ℝ} (hl : 1 / 4 < s) (hu : s < 8 / 27) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  refine middle_merge_both (square_root_third_outer hl (by linarith))
    (Q := fun n => 60 ∣ n) ?_ (by intro n _; omega)
  rcases le_or_gt s (31 / 120) with h | h
  · exact square_root_early_plateau hl h
  exact middle_merge_both (square_root_early_multiple hl hu)
    (square_root_seven_early h hu) (by intro n hn; omega)

end Erdos361.Reciprocal
