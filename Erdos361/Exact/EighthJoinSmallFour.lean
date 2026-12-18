module

public import Erdos361.Exact.EighthJoinSmallTypes
import Erdos361.Exact.EighthJoinFourBottom
import Erdos361.Exact.EighthJoinFourEight
import Erdos361.Exact.EighthJoinFourGap
import Erdos361.Exact.EighthJoinFourPower
import Erdos361.Exact.EighthJoinFourSliver
import Mathlib.Tactic.Linarith

/-! # The short prefix of Lev parameter four below one eleventh -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A large third window violates the fivefold projection.
Otherwise the remaining prefix is too large for the gaps forced
by the three-window comparisons. -/
theorem eighth_join_small_four {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 11) (hc : LongThirdCap U S P)
    (X : EighthJoinSmallDonor U S P a 4) : False := by
  rcases lt_or_ge (a / 5) (windowMass P a (23 / 60 - 2 * a)) with h | h
  · exact eighth_join_four_power D hl hu hc X h
  rw [windowMass, show 23 / 60 - 2 * a - a = 23 / 60 - 3 * a by linarith] at h
  have hq : 1 / 12 - 13 * a / 15 ≤ P (23 / 60 - 3 * a) := by linarith [X.hp]
  rcases le_total (113 / 1250) a with ha | ha
  · exact eighth_join_four_sliver D ha hu hc hq
  have h₈ := eighth_join_four_eight_mass D hl hu
  have hl' : 10 / 119 ≤ a := by linarith
  obtain ⟨h₁, h₂⟩ := eighth_join_four_gaps D hl hu hc
  have hgap := h₁.trans (eighth_join_four_gap D hl' ha hc h₈)
  exact eighth_join_four_bottom D hl' hu hq hgap ((eighth_join_four_inner D hl' hu hc).trans hgap) h₂

end Erdos361.Reciprocal
