module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row16.G15Main
import Erdos361.UpperBound.Rows.Row16.LargeCorridorWindow
import Erdos361.UpperBound.Rows.Row16.LateLowerSmall
import Erdos361.UpperBound.Rows.Row16.LateUpperSmall
import Erdos361.UpperBound.Rows.Row16.MiddleMinimumMain
import Erdos361.UpperBound.Rows.Row16.R40Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Combining the checked cutoff and scale ranges of Row 16 -/

@[expose] public section

namespace Erdos361.Row16

/-- The lower cutoff ranges of Row 16 cover every eligible scale. -/
theorem early_scaled_all {s : ℝ} (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 27) :
    ScaledPrefixBound 60 s ((2*s-1/6)/7) 0 s := by
  by_cases h : s ≤ 8 / 29
  · exact r40_scaled hs₀ h
  · exact g15_scaled (by linarith only [le_of_not_ge h]) hs₁

/-- The middle and large minimum branches agree at twice the ramp. -/
theorem late_middleLarge_scaled {s : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2*s-1/6)/7) (17 / 200) s := by
  apply ScaledPrefixBound.of_cover
  intro a ha has
  by_cases h : a ≤ 2 * ((2*s-1/6)/7)
  · exact ⟨17 / 200, 2 * ((2*s-1/6)/7), ha, h, middle_minimum_scaled hs₀ hs₁⟩
  · exact ⟨2 * ((2*s-1/6)/7), s, le_of_not_ge h, has, large_corridor_scaled hs₀ hs₁⟩

/-- The whole cutoff band of Row 16 satisfies the prefix bound at every scale. -/
theorem scaled_all {s : ℝ} (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2*s-1/6)/7) 0 s := by
  by_cases hcut : s ≤ 8 / 27
  · exact early_scaled_all hs₀ hcut
  have hlate := le_of_not_ge hcut
  apply ScaledPrefixBound.of_cover
  intro a ha has
  by_cases hsmall : a ≤ 17 / 200
  · have hsmallBound : ScaledPrefixBound 60 s ((2*s-1/6)/7) 0 (17 / 200) := by
      by_cases h : s ≤ 256 / 825
      · exact late_lower_small_scaled hlate h
      · exact late_upper_small_scaled (le_of_not_ge h) hs₁
    exact ⟨0, 17 / 200, ha, hsmall, hsmallBound⟩
  · exact ⟨17 / 200, s, le_of_not_ge hsmall, has, late_middleLarge_scaled hlate hs₁⟩

end Erdos361.Row16

namespace Erdos361

/-- The order-seven ramp gives Row 16 of the middle upper-bound table. -/
theorem row16_holds : (⟨60, 31 / 120, 19 / 60, 2 / 7, -1 / 42⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h := (Row16.scaled_all hs₀ hs₁).middleThreshold le_rfl le_rfl
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  ring

end Erdos361
