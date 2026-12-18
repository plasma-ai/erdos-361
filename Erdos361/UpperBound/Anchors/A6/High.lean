module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A5.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.NormNum

/-! # Anchor A6 at large minima

On multiples of 420 with `a ≥ 17/133`, anchor A5 bounds `P(37/84)` by `3/28`, and
`10/23 < 37/84` gives the same bound at `10/23` by inclusion. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A6

open Shared

/-- **A6 at large minima.** On multiples of 420 with `a ≥ 17/133`, `P(10/23) ≤ 3/28`. -/
theorem profile_le_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 17 / 133 ≤ a) :
    P (10 / 23) ≤ 3 / 28 :=
  (profile_monotone hP.toIsProfile (by norm_num)).trans (A5.profile_le hP h420 ha)

end Erdos361.A6
