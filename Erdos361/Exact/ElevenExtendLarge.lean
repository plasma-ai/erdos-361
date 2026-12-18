module

public import Erdos361.Exact.ElevenExtendLargePair
import Erdos361.Exact.ElevenExtendLargeLev
import Erdos361.Exact.ElevenExtendLargeTrim
import Erdos361.Exact.ElevenExtendShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Large minimum scales under a full terminal interval below one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The equal pair either forces a contradictory shell or a full interval
starting at (1+a)/4. In the latter case two fourfold sums rule out a
minimum strictly below one quarter. -/
theorem eleven_extend_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ s) (hu : s ≤ 1 / 3) (ht : 0 ≤ t) (hts : t < s)
    (htail : P s - P t = s - t) (hm : s - 1 / 4 ≤ P s) (ha : (1 - s) / 5 ≤ a) :
    P (1 / 4) = 0 := by
  apply Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_contra! hb
  have hpair := eleven_extend_self_pair hP hS hl hu ht hts htail ha
  rcases lt_or_ge a (1 / 7) with hlo | hlo
  · exact eleven_extend_shell hP hl hu hm ha hlo hpair
  have hhi : a ≤ 1 / 6 := by
    linarith [eleven_extend_large_first hP hS hl hts htail hm hlo hb]
  rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    ((1 + a) / 4 - a) (by linarith), sub_zero] at hpair
  have hfull : P s - P ((1 + a) / 4) = s - (1 + a) / 4 := by
    linarith [Shared.profile_sub_le hP.toIsProfile (by linarith : (1 + a) / 4 ≤ s)]
  exact eleven_extend_large_last hP hl hu hlo hhi rfl hfull
    (eleven_extend_large_trim hP hl hu hlo hhi rfl hfull hm)

end Erdos361.Reciprocal
