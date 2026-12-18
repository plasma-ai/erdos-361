module

public import Erdos361.Exact.ThirdJoinLarge
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The equal pair below nineteen sixtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The equal pair at (1+a)/4 bounds the mass up to that point by a/4.
If the point reaches the cutoff, the required minimum leaves too few
sites. Otherwise the remaining interval cannot supply the deficit. -/
theorem seven_late_self_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 256 / 825 ≤ s) (hu : s < 19 / 60)
    (hm : P s = (2 * s - 1 / 6) / 7) (ha : 1 / 7 ≤ a) : False := by
  have h := third_join_self_pair hP (hS.mono fun _ hn => hn.1) hl hu.le hm (by linarith)
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rw [windowMass, hz ((1 + a) / 4 - a) (by linarith), sub_zero] at h
  rcases le_total ((1 + a) / 4) s with ht | ht
  · linarith [Shared.profile_sub_le hP.toIsProfile ht]
  have hsa : a ≤ s := by
    by_contra! hlt
    linarith [hz s hlt.le]
  linarith [Shared.profile_monotone hP.toIsProfile ht,
    Shared.profile_sub_le hP.toIsProfile hsa, hz a le_rfl]

end Erdos361.Reciprocal
