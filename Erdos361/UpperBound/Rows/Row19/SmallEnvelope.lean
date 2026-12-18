module

public import Erdos361.UpperBound.Rows.Row19.Cutoffs
import Mathlib.Tactic.Linarith

/-! # The arithmetic of the low-scale missing-eleven envelope -/

@[expose] public section

namespace Erdos361.Row19

/-- The sum of the two cutoffs in the four-plus-four paired comparison. -/
noncomputable def quarterBudget (a : ℝ) : ℝ := (1 + a) / 4

/-- The initial strip, paired cap and terminal rounding fee in the short-scale estimate. -/
noncomputable def shortEnvelope (θ s a : ℝ) : ℝ :=
  max 0 (quarterBudget a - s - a) / 16 + θ * (s - quarterBudget a / 2) + 7 * a / 32

/-- The entire low-scale rectangle satisfies the initial-strip and pairing budgets. -/
theorem smallEnvelope_budgets {s a : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 27) :
    0 < quarterBudget a - s ∧ quarterBudget a - s < quarterBudget a / 2 ∧
    quarterBudget a / 2 < s ∧ 28 * (quarterBudget a - s) ≤ 1 + a := by
  unfold quarterBudget
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The low-scale envelope with paired cap `8/27` clears the ramp by the margin. -/
theorem smallEnvelope_le_ramp {s a : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (ha : a ≤ 1 / 50) : shortEnvelope (8 / 27) s a ≤ ramp s - 73 / 777600 := by
  unfold shortEnvelope quarterBudget ramp
  rcases le_total ((1 + a) / 4 - s - a) 0 with h | h
  · rw [max_eq_left h]
    linarith only [hs, hs', ha]
  · rw [max_eq_right h]
    linarith only [hs, hs', ha]

/-- The envelope with paired cap `2/7` lies below the ramp for scales through `1/45`. -/
theorem cappedEnvelope_le_ramp {s a : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (ha : a ≤ 1 / 45) : shortEnvelope (2 / 7) s a ≤ ramp s := by
  unfold shortEnvelope quarterBudget ramp
  rcases le_total ((1 + a) / 4 - s - a) 0 with h | h
  · rw [max_eq_left h]
    linarith only [hs, hs', ha]
  · rw [max_eq_right h]
    linarith only [hs, hs', ha]

/-- The envelope with paired cap `3/11` lies below the ramp for scales through `23/625`. -/
theorem pairedEnvelope_le_ramp {s a : ℝ} (hs : 2 / 9 ≤ s) (ha : a ≤ 23 / 625) :
    shortEnvelope (3 / 11) s a ≤ ramp s := by
  unfold shortEnvelope quarterBudget ramp
  rcases le_total ((1 + a) / 4 - s - a) 0 with h | h
  · rw [max_eq_left h]
    linarith only [hs, ha]
  · rw [max_eq_right h]
    linarith only [hs, ha]

end Erdos361.Row19
