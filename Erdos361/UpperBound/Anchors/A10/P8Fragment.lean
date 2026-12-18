module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The remaining site interval between the P8 late and high ranges -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- Once the top two windows cost at most half a period, the site bound on the retained
prefix suffices on `[13/140,3/28]`. -/
theorem p8_fragment_le_of_pair {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile l S P a)
    (ha₀ : 13 / 140 ≤ a) (ha₁ : a ≤ 3 / 28)
    (hpair : windowMass P a (2 / 7 - a) + windowMass P a (2 / 7) ≤ a / 2) :
    P (2 / 7) ≤ 3 / 56 := by
  have hzero := Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  have hrem : P (2 / 7 - 2 * a) ≤ max 0 (2 / 7 - 3 * a) := by
    by_cases h : 2 / 7 - 2 * a ≤ a
    · rw [hzero _ h]
      exact le_max_left _ _
    · have hwidth := Shared.profile_sub_le hP.toIsProfile (z := a) (w := 2 / 7 - 2 * a)
        (by linarith)
      rw [hzero a le_rfl] at hwidth
      exact (show P (2 / 7 - 2 * a) ≤ 2 / 7 - 3 * a by linarith).trans (le_max_right _ _)
  simp only [windowMass] at hpair
  rw [show (2 / 7 : ℝ) - a - a = 2 / 7 - 2 * a by ring] at hpair
  rcases le_total (2 / 7 - 3 * a) 0 with h | h
  · rw [max_eq_left h] at hrem
    linarith
  · rw [max_eq_right h] at hrem
    linarith

end Erdos361.A10
