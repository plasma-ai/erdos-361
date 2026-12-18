module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row10.Row
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.HalfLarge
import Erdos361.Exact.HalfPair
import Erdos361.Exact.HalfReverse
import Erdos361.Exact.HalfZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability of the limiting profile near one half

The prefix bound at 17/36 forces full growth above that cutoff. This excludes
a vanishing minimum scale and bounds every reversed pair of residue windows.
The resulting minimum scale makes the reflected interval argument applicable.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A competitive profile on multiples of six has zero mass through one third. -/
theorem half_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 17 / 36 < c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) :
    P (1 / 3) = 0 := by
  have hrow := row10_holds (17 / 36) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 6 (17 / 36) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  have htail : P c - P (17 / 36) = c - 17 / 36 := by
    linarith [Shared.profile_sub_le hP.toIsProfile hc.le]
  have ha : 0 < a := by linarith [half_small_scale hP hS hc hch htail hm]
  have hpair := half_pair hP hS hc hch htail ha
  have hlarge := half_reverse hP hc hch hm ha hpair
  exact Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _
    (half_large hP hS hc hch hm hlarge)

end Erdos361.Reciprocal
