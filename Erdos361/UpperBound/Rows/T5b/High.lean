module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Rows 21 and 26: the high minimum scales and the row glue

Above `a = 327/5000`, anchor A1 bounds the profile at `67/220` by `3/55` on multiples of 420
(`Anchors/A1/Main.lean`). Monotonicity below `67/220` and the growth of the cutoff above it
give `J(s) = max(3/55, s - 1/4)` at every cutoff `s`. A row then follows from a scale cover at each
of its cutoffs, as in `Row20.holds_of_scaled`.
-/

@[expose] public section

namespace Erdos361.T5b

open Shared

/-- **High scales.** On multiples of a multiple `D` of 420, above `327/5000`, the cutoff `s`
has the bound `v` whenever `3/55 ≤ v` and `s - 1/4 ≤ v`. -/
theorem high {D : ℕ} (hD : 420 ∣ D) {s v aHi : ℝ} (hv : 3 / 55 ≤ v) (hv' : s - 1 / 4 ≤ v) :
    ScaledPrefixBound D s v (327 / 5000) aHi :=
  scaledPrefixBound_of_profiles fun _ _ _ _ hP hS _ haLo haHi hex => by
    have hA := ((A1.scaledPrefixBound aHi).restrict hD).profile_le hP hS haLo haHi
    rcases le_total s (67 / 220) with h | h
    · have := profile_monotone hP.toIsProfile h
      linarith
    · have := profile_sub_le hP.toIsProfile h
      linarith

/-- **Row glue.** A row holds once each of its cutoffs has its bound at every scale. -/
theorem holds_of_scaled {D : ℕ} {lo hi m c : ℚ} (hlo : (0 : ℝ) ≤ lo) (hhi : (hi : ℝ) ≤ 1)
    (hv : ∀ s : ℝ, (lo : ℝ) ≤ s → s ≤ hi → 0 ≤ (m : ℝ) * s + c)
    (h : ∀ s : ℝ, (lo : ℝ) ≤ s → s ≤ hi → ScaledPrefixBound D s ((m : ℝ) * s + c) 0 s) :
    (⟨D, lo, hi, m, c⟩ : MiddleRow).Holds := fun s hs hs' =>
  (h s hs hs').middleThreshold le_rfl le_rfl (hlo.trans hs) (hs'.trans hhi) (hv s hs hs')

end Erdos361.T5b
