module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row16MiddleMinimum.Sound
import Erdos361.UpperBound.Rows.Row16.G15Main
import Erdos361.UpperBound.Rows.Row16.MiddleMinimum
import Mathlib.Tactic.Linarith

/-! # The middle-minimum late cutoff branch of Row 16 -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- The Row 16 ramp on the late cutoff band for minimum scales from `17/200`
through twice the ramp. -/
theorem middle_minimum_scaled {s : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (17 / 200) (2 * ((2 * s - 1 / 6) / 7)) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha₀ ha₁ hex
  have h60 := hS.mono fun _ hn => hn.1
  have h := middle_minimum_constraints hP hS hs₀ hs₁ ha₀ ha₁ hex
    (fun hy hu huv _ hb hh => halfPairCap hP h60 (by linarith only [hs₀]) hs₁ hy hu huv hb hh hex)
  exact Certificates.Row16MiddleMinimum.no_middle_excess hs₀ hs₁ ha₀ ha₁ hex h.three_window
    h.generic_pair h.half_pair h.forbidden h.seventh

end Erdos361.Row16
