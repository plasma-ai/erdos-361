module

public import Erdos361.UpperBound.General.Windows

/-! # Equality at the upper end of the order-ten plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

structure TenSideHighData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  ha : 327 / 5000 ≤ a
  hm : P (67 / 220) = 3 / 55
  hpair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
    windowMass P a u + windowMass P a v ≤ a / 2

end Erdos361.Reciprocal
