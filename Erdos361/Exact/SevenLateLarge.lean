module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.SevenLateLev
import Erdos361.Exact.SevenLateSelfPair
import Erdos361.Exact.ThirdJoinCorridor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Large minimum scales on the order-seven ramp below nineteen sixtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The translated intervals leave only a triangle above five sixteenths.
Its mass at the right endpoint already contradicts the corridor bound. -/
theorem seven_late_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 256 / 825 ≤ s) (hu : s < 19 / 60) (hm : P s = (2 * s - 1 / 6) / 7) :
    a < 2 * ((2 * s - 1 / 6) / 7) := by
  by_contra! ha
  rcases lt_or_ge a (1 / 7) with hb | hb
  · obtain ⟨hs, ha'⟩ := seven_late_triangle hP hS hl hu hm ha hb
    exact third_join_corridor_bound hP hS
      (by linarith [Shared.profile_monotone hP.toIsProfile hu.le]) (by linarith) hb
  · exact seven_late_self_pair hP hS hl hu hm hb

end Erdos361.Reciprocal
