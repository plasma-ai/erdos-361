module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A3.High
import Erdos361.UpperBound.Anchors.A3.Minimums
import Erdos361.UpperBound.Anchors.A3.Overlap
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # Anchor A3 as a scaled prefix bound

On multiples of 420 with `a ≥ 29/215`, `P(23/60) ≤ 1/12`, so inclusion and the site bound give
`P(z) ≤ max(1/12, z - 3/10)` at every cutoff `z`. -/

@[expose] public section

namespace Erdos361.A3

open Shared

/-- **Anchor A3.** On multiples of 420 with least scales from `29/215`,
`P(z) ≤ max(1/12, z - 3/10)` at every cutoff `z`. -/
theorem scaledPrefixBound (z aHi : ℝ) :
    ScaledPrefixBound 420 z (max (1 / 12) (z - 3 / 10)) (29 / 215) aHi := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hd _ ha₀ _ hgt => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hd.mono fun _ h => h.1
  have h₀ : P (23 / 60) ≤ 1 / 12 := by
    rcases le_total a (1 / 7) with h | h
    · exact twentyThreeSixtieths_le_of_overlap hP h420 ha₀ h
    rcases le_total a (1 / 6) with h' | h'
    · exact twentyThreeSixtieths_le_of_seventh hP h420 h h'
    · exact twentyThreeSixtieths_le hP h420 h'
  have h := T7.profile_le_of_le hP.toIsProfile h₀ z
  rw [show (1 : ℝ) / 12 + (z - 23 / 60) = z - 3 / 10 by ring] at h
  linarith

end Erdos361.A3
