module

public import Erdos361.UpperBound.General.Windows

/-! # Middle minima at the two order-ten transitions -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Equality on the rising segment of order thirteen. -/
structure TenSideMidRamp (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  hl : 133 / 440 ≤ s
  hu : s < 11 / 36
  ha : 1 / 25 < a
  hb : a < 327 / 5000
  hm : P s = (4 * s - 1 / 2) / 13
  hp : WindowPairCap P a

/-- Equality at the transition from order ten to order eleven. -/
structure TenSideMidSwitch (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)
  ha : 1 / 25 < a
  hb : a < 327 / 5000
  hm : P (67 / 220) = 3 / 55
  hp : WindowPairCap P a

end Erdos361.Reciprocal
