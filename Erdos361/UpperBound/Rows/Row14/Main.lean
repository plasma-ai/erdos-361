module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row14.Left
import Erdos361.UpperBound.Rows.Row14.NearHalfStrip
import Erdos361.UpperBound.Rows.Row14.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 14 of the middle upper-bound table

On multiples of 30 with `s ∈ [2/5, 11/24]`, every least positive member of scale at most `s` has
`P(s) ≤ (3s - 1/2)/7`: `Row14.scaledPrefixBound_left` on `[2/5, 29/70]`,
`Row14.scaledPrefixBound_strip` on `[29/70, 4/9]` and `Row14.scaledPrefixBound_nearHalf` on
`[4/9, 11/24]`. -/

@[expose] public section

namespace Erdos361.Row14

/-- Row 14's bound holds on its full cutoff interval and at every eligible least scale. -/
theorem scaled_all {s : ℝ} (hs₀ : 2 / 5 ≤ s) (hs₁ : s ≤ 11 / 24) :
    ScaledPrefixBound 30 s ((3 * s - 1 / 2) / 7) 0 s := by
  rcases le_total s (29 / 70) with h₁ | h₁
  · exact scaledPrefixBound_left hs₀ h₁
  rcases le_total s (4 / 9) with h₂ | h₂
  · exact scaledPrefixBound_strip h₁ h₂
  · exact scaledPrefixBound_nearHalf h₂ hs₁

end Erdos361.Row14

namespace Erdos361

/-- The bound `(3s - 1/2)/7` on multiples of 30 gives Row 14 of the middle upper-bound table. -/
theorem row14_holds : (⟨30, 2 / 5, 11 / 24, 3 / 7, -1 / 14⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h := (Row14.scaled_all hs₀ hs₁).middleThreshold le_rfl le_rfl
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  ring

end Erdos361
