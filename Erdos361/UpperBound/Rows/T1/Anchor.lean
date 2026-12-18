module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # The reciprocal anchor for T1 -/

@[expose] public section

open Filter

namespace Erdos361.T1

/-- A standing profile on multiples of six has mass at most `1/12` at `1/3`. -/
theorem profile_le_third {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile l S P a)
    (hS : ∀ᶠ n in l, 6 ∣ n ∧ 0 < leastPositive (S n)) : P (1 / 3) ≤ 1 / 12 := by
  have h := middleThreshold_six_fourth (s := 1 / 3) (by norm_num) le_rfl
  have := (h.scaledPrefixBound a a).profile_le hP hS le_rfl le_rfl
  linarith

end Erdos361.T1
