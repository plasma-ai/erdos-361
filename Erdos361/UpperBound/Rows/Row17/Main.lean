module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row17.Large
import Erdos361.UpperBound.Rows.Row17.MediumLower
import Erdos361.UpperBound.Rows.Row17.MediumUpper
import Erdos361.UpperBound.Rows.Row17.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 17 of the middle upper-bound table -/

@[expose] public section

namespace Erdos361.Row17

/-- Row 17's bound holds on its full cutoff interval and at every eligible least scale. -/
theorem scaled_all {s : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) :
    ScaledPrefixBound 60 s ((3 * s - 1 / 2) / 7) 0 s := by
  apply ScaledPrefixBound.of_cover
  intro a ha has
  by_cases hsmall : a ≤ 1 / 10
  · exact ⟨0, 1 / 10, ha, hsmall, small_scaled hs₀ hs₁⟩
  by_cases hlarge : 1 / 8 ≤ a
  · exact ⟨1 / 8, s, hlarge, has, large_scaled hs₀ hs₁⟩
  have hmed : ScaledPrefixBound 60 s ((3 * s - 1 / 2) / 7) (1 / 10) (1 / 8) := by
    by_cases hlow : s ≤ 3 / 8
    · exact medium_lower hs₀ hlow
    · exact medium_upper_scaled (le_of_not_ge hlow) hs₁
  exact ⟨1 / 10, 1 / 8, le_of_not_ge hsmall, le_of_not_ge hlarge, hmed⟩

end Erdos361.Row17

namespace Erdos361

/-- The central order-seven ramp gives Row 17 of the middle upper-bound table. -/
theorem row17_holds : (⟨60, 13 / 36, 2 / 5, 3 / 7, -1 / 14⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h := (Row17.scaled_all hs₀ hs₁).middleThreshold le_rfl le_rfl
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  ring

end Erdos361
