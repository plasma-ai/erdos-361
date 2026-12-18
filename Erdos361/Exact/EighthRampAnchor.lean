module

public import Erdos361.Exact.EighthRampData
import Erdos361.Exact.EighthRampCeilings
import Erdos361.Exact.EighthRampPair
import Erdos361.Exact.EighthRampTiny
import Erdos361.UpperBound.Anchors.A2.Main
import Erdos361.UpperBound.Anchors.A3.Bound
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The anchor on the order-eleven ramp above three eighths

Positive loss in the multiples of eleven forces the minimum scale
above one twenty-fourth. The anchor bound then holds, and the ramp
touches its continuation only at the two endpoints.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Only the moving window comparison and the short donor range
are needed in addition to the tiny-scale and anchor bounds. -/
theorem eighth_ramp_anchor (D : EighthRampData U S P a s)
    (hwindows : 1 / 285 ≤ a → a ≤ 1 / 24 → False)
    (hlarge : 1 / 12 < P (23 / 60) → 1 / 10 < a → a < 29 / 215 → False) :
    (s = 91 / 240 ∨ s = 27 / 70) ∧ 1 / 24 < a ∧ P (23 / 60) = 1 / 12 := by
  have ha : 1 / 24 < a := by
    by_contra! h
    rcases le_total a (1 / 285) with ht | ht
    · exact eighth_ramp_tiny D (eighth_ramp_pair D) (eighth_ramp_windowLev D) ht
    · exact hwindows ht h
  have hS := D.hD.and D.hx
  have hT : P (23 / 60) ≤ 1 / 12 := by
    rcases le_or_gt a (1 / 10) with h | h
    · exact A2.scaledPrefixBound.profile_le D.hP hS ha.le h
    rcases lt_or_ge a (29 / 215) with h' | h'
    · exact le_of_not_gt fun hT => hlarge hT h h'
    · have hc := (A3.scaledPrefixBound (23 / 60) a).profile_le D.hP hS h' le_rfl
      norm_num at hc
      exact hc
  rcases le_total s (23 / 60) with hs | hs
  · have hp := profile_monotone D.hP.toIsProfile hs
    exact ⟨Or.inl (by linarith [D.hm, D.hl]), ha, by linarith [D.hm, D.hl]⟩
  · have hp := profile_sub_le D.hP.toIsProfile hs
    exact ⟨Or.inr (by linarith [D.hm, D.hu]), ha, by linarith [D.hm, D.hu]⟩

end Erdos361.Reciprocal
