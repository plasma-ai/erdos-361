module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Statements

/-! # Equality on the order-seven ramp below eight twenty-sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Data for a profile which attains the order-seven bound but
misses a positive proportion of the multiples of seven. -/
structure SevenEarlyData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hx : ∀ᶠ n in U, 0 < leastPositive (S n)
  hd : ∀ᶠ n in U, 60 ∣ n
  hl : 31 / 120 < s
  hu : s < 8 / 27
  ha : 0 ≤ a
  hm : P s = (2 * s - 1 / 6) / 7
  h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s

end Erdos361.Reciprocal
