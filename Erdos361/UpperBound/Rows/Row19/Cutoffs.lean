module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cutoff transfers and the high-scale range of middle row 19 -/

@[expose] public section

namespace Erdos361.Row19

/-- The affine missing-eleven ramp on `[2/9,19/80]`. -/
noncomputable def ramp (s : ℝ) : ℝ := 3 / 11 * s - 3 / 110

/-- A prefix bound persists at every smaller cutoff. -/
theorem cutoff_le {d : ℕ} {s u v aLo aHi : ℝ}
    (h : ScaledPrefixBound d u v aLo aHi) (hs : s ≤ u) :
    ScaledPrefixBound d s v aLo aHi := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  exact (not_lt_of_ge ((Shared.profile_monotone hP.toIsProfile hs).trans
    (h.profile_le hP hS haLo haHi))) hex

/-- Increasing the cutoff increases the prefix bound by at most the width of the added shell. -/
theorem cutoff_ge {d : ℕ} {s u v aLo aHi : ℝ}
    (h : ScaledPrefixBound d u v aLo aHi) (hs : u ≤ s) :
    ScaledPrefixBound d s (v + (s - u)) aLo aHi := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  have hbound := h.profile_le hP hS haLo haHi
  have hshell := Shared.profile_sub_le hP.toIsProfile hs
  linarith

/-- A deficit `σ` at `z` supplies the ramp on the full closed cutoff interval
`[z - 11σ/3, z + 11σ/8]`. -/
theorem collar {s z σ aLo aHi : ℝ}
    (h : ScaledPrefixBound 420 z (ramp z - σ) aLo aHi)
    (hs : z - 11 * σ / 3 ≤ s) (hs' : s ≤ z + 11 * σ / 8) :
    ScaledPrefixBound 420 s (ramp s) aLo aHi := by
  rcases le_total s z with hle | hge
  · apply (cutoff_le h hle).mono _ le_rfl le_rfl
    unfold ramp
    linarith
  · apply (cutoff_ge h hge).mono _ le_rfl le_rfl
    unfold ramp
    linarith

/-- The Trim anchor gives row 19 for all least positive scales at least `1/10`. -/
theorem scaled_trim {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) (1 / 10) s := by
  apply ((Anchors.trim_le_max s s).restrict (show 6 ∣ 420 by decide)).mono _ le_rfl le_rfl
  apply max_le
  · unfold ramp
    linarith
  · unfold ramp
    linarith

end Erdos361.Row19
