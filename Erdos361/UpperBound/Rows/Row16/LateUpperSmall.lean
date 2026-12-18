module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row16UpperCover.Sound
import Erdos361.UpperBound.Rows.Row16.FloorRetained
import Erdos361.UpperBound.Rows.Row16.LateInterleaved
import Erdos361.UpperBound.Rows.Row16.VerySmall
import Mathlib.Tactic.Linarith

/-! # The late upper cutoff strip at small minimum scales -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- The late upper strip satisfies the order-seven ramp for all minima through
(17/200), including vanishing minima. -/
theorem late_upper_small_scaled {s : ℝ} (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 (17 / 200) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ _ ha₁ hex
  have hcut : 8 / 27 ≤ s := by linarith only [hs₀]
  by_cases hsmall : a ≤ (2 / 3) * (1 / 3 - s)
  · exact hex.not_ge ((very_small_scaled hcut hs₁).profile_le hP hS ha₀ hsmall)
  have ha := le_of_not_ge hsmall
  have h60 := hS.mono fun _ hn => hn.1
  obtain ⟨W⟩ := upper_interleaved_cover hs₀ hs₁ ha ha₁
  exact hex.not_ge (late_interleaved_profile_of_witness hP h60 hs₀ hs₁ ha ha₁ W
    (fun hex' _ hA₀ hA₁ => floor_retained_prefix hP h60 hcut hs₁ hA₀ hA₁ hex'))

end Erdos361.Row16
