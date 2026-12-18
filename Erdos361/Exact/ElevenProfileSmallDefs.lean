module

public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.UpperBound.Rows.Row20.SmallTripledPhysical

/-! # The small-scale quotient estimate at equality -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open A15 Row20

/-- A competing profile that misses a positive fraction of the multiples of eleven
has the same bound on the projected pairs as a strict excess over the ramp. -/
def ElevenSmallTripledCapsAt (rate : SmallTripledRate) (lo hi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    3 / 55 ≤ P (3 / 10) → ¬ElevenFull U S 11 → benchmark < P anchor → lo ≤ a → a ≤ hi →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ u → u ≤ ⌊anchor * n⌋₊ →
      3 * (t + u) + 1 ≤ n + leastPositive (S n) → ∀ e ∈ rate.orders, e ≠ 8 → e ≠ 18 →
        ActualTripledQuotient (S n) n (leastPositive (S n)) e t u →
        let X := (rowResidues (S n) (leastPositive (S n)) t).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        let Y := (rowResidues (S n) (leastPositive (S n)) u).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
        ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
          ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤
          (rate.value + η) * leastPositive (S n)

end Erdos361.Reciprocal
