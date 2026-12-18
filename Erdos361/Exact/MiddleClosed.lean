module

public import Erdos361.Exact.MiddleAll
public import Erdos361.Exact.FifthsExact
public import Erdos361.Exact.FifthsBridgeTable
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both counts from two fifths to three fifths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Between two fifths and three sevenths use the five-row table
for the two rounded cutoffs on multiples of 420. -/
noncomputable def middleClosedCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s = 2 / 5 then
    if 30 ∣ n then (n / 10 + 2, n / 5 + 1)
    else (directOffThirty (2 / 5) n, directOffThirty (3 / 5) n)
  else if s < 3 / 7 ∧ 420 ∣ n then
    fifthsBridgeCounts s n
  else middleCounts s n

theorem middle_closed {s : ℝ} (hl : 2 / 5 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleClosedCounts s n := by
  rcases hl.eq_or_lt with rfl | h
  · simpa only [middleClosedCounts, ite_true, show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num]
      using fifths_all
  rcases lt_or_ge s (3 / 7) with hs | hs
  · filter_upwards [fifths_bridge_table h hs, middle_off_420 h hu] with n hb ho
    simp only [middleClosedCounts, ite_eq_right h.ne', hs, true_and]
    split
    · exact hb ‹_›
    · exact ho ‹_›
  simpa only [middleClosedCounts, ite_eq_right h.ne', hs.not_gt, false_and, ite_false]
    using middle_all hs hu

theorem square_root_middle_closed {s : ℝ} (hl : 2 / 5 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  rcases hl.eq_or_lt with rfl | h
  · rw [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num]
    exact square_root_fifths
  rcases lt_or_ge s (3 / 7) with hs | hs
  · exact middle_merge_both (square_root_middle_off_420 h hu)
      (square_root_fifths_bridge h hs) (by intro n _; omega)
  exact square_root_middle_all hs hu

end Erdos361.Reciprocal
