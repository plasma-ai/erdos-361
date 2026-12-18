module

public import Erdos361.Exact.FirstPlateauRanges
import Erdos361.Exact.FirstPlateauQuarterProof

/-! # Small minima at the left end of the order-seven bands -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A profile attaining the endpoint bound has minimum above 9/140. -/
theorem first_plateau_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hm : P (79 / 280) = 1 / 20) : 9 / 140 < a :=
  Row1.FirstPlateau.ranges
    (Row1.FirstPlateau.quarter_cap Row1.QuarterPairReplay.FirstPlateau.comparison) hP hS ha hm

end Erdos361.Reciprocal
