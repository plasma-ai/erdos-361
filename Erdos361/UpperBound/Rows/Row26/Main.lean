module

public import Erdos361.UpperBound.Rows.Row26.Low

import Erdos361.UpperBound.Rows.Row26.G27RectangleUpper
import Erdos361.UpperBound.Rows.Row26.G27Short
import Erdos361.UpperBound.Rows.Row26.G27TerminalSix
import Erdos361.UpperBound.Rows.Row26.GateRight
import Erdos361.UpperBound.Rows.Row26.LeftGrowthUpper
import Erdos361.UpperBound.Rows.Row26.LeftRectangleUpper
import Erdos361.UpperBound.Rows.Row26.LeftShells
import Erdos361.UpperBound.Rows.Row26.LeftTerminal
import Erdos361.UpperBound.Rows.Row26.RightRectangleLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Row 26 bound -/

@[expose] public section

namespace Erdos361.Row26

open Shared

/-- The scale bounds cover the full cutoff interval of Row 26. -/
theorem holds :
    (⟨4620, 133 / 440, 11 / 36, 4 / 13, -1 / 26⟩ : MiddleRow).Holds := by
  refine holds_of_scaled fun s hl hr => ?_
  rcases le_total s (7 / 23) with hs | hs
  · have hrect : ScaledPrefixBound 4620 s (bound s) (133 / 5720) (1 / 25) := by
      refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
      rcases le_total a (7 / 250) with ha | ha
      · exact ⟨_, _, ha₀, ha, leftRectanglesLow hl hs⟩
      rcases le_total a (39 / 1000) with ha' | ha'
      · exact ⟨_, _, ha, ha', leftRectanglesUpper hl hs⟩
      · exact ⟨_, _, ha', ha₁, rectanglesTop hl hs⟩
    refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
    rcases le_total a (1 / 25) with ha | ha
    · exact ⟨_, _, ha₀, ha, low hl hs hrect⟩
    rcases le_total a (421 / 10000) with ha' | ha'
    · exact ⟨_, _, ha, ha', intermediate hl hs⟩
    rcases le_total a (1 / 23) with ha | ha
    · exact ⟨_, _, ha', ha, mixed hl hs⟩
    rcases le_total a (91 / 1650) with ha' | ha'
    · exact ⟨_, _, ha, ha', shell hl hs⟩
    rcases le_total a (623 / 10000) with ha | ha
    · exact ⟨_, _, ha', ha, growth hl hs⟩
    rcases le_total a (8 / 125) with ha' | ha'
    · exact ⟨_, _, ha, ha', transition_left hl hs⟩
    rcases le_total a (327 / 5000) with ha | ha
    · exact ⟨_, _, ha', ha, terminal_left hl hs⟩
    · exact ⟨_, _, ha, ha₁, high hl hr s⟩
  · have hterminal : max (623 / 10000) ((9 * s - 1) / 28) ≤
        min (631 / 10000) (8 * bound s / 7) := by
      unfold bound
      exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
    have hterm := G27.terminal4620_bound hs hr
    refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
    rcases le_total a ((1 - 3 * s) / 5) with ha | ha
    · exact ⟨_, _, ha₀, ha, smallMinimum_right hs hr⟩
    rcases le_total a (133 / 5720) with ha' | ha'
    · exact ⟨_, _, ha, ha', shiftedReverse_right hs hr⟩
    rcases le_total a (7 / 250) with ha | ha
    · refine ⟨_, _, ha', ha, rightRectanglesLow_of_doubled hs hr ?_⟩
      intro U S P a hP hdiv haL _ hex
      exact movingDoubled_right hP hdiv haL hs hr hex
    rcases le_total a (1 / 25) with ha' | ha'
    · refine ⟨_, _, ha, ha', G27.right_rectangles_upper_of_doubled hs hr ?_⟩
      intro U S P a hP hdiv haL _ hex
      exact movingDoubled_right hP hdiv (by linarith only [haL]) hs hr hex
    rcases le_total a ((4 * s - 1) / 5) with ha | ha
    · exact ⟨_, _, ha', ha, G27.short_bound hs hr⟩
    rcases le_total a (min (631 / 10000) (8 * bound s / 7)) with ha' | ha'
    · exact ⟨_, _, ha, ha', G27.thirteen_bound hs hr⟩
    rcases le_total a (327 / 5000) with ha | ha
    · exact ⟨_, _, hterminal.trans ha', ha, hterm⟩
    · exact ⟨_, _, ha, ha₁, high hl hr s⟩

end Erdos361.Row26
