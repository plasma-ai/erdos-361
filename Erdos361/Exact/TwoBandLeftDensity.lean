module

public import Erdos361.Exact.FinalTransfer

/-! # The alternatives at the start of the order-seven bands -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

def TwoBandLeftControl (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) → 0 ≤ a →
    s - 13 / 56 ≤ P s → P s = s - 13 / 56 ∧
      (P (1 / 7) - P (1 / 8) = 1 / 56 ∨ s = 79 / 280 ∧ P (1 / 4) - P (1 / 5) = 1 / 20)

/-- The competing order-four interval is possible only at the left endpoint. -/
def TwoBandLeftDense (s : ℝ) (n : ℕ) (A : Finset ℕ) : Prop :=
  10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n ∨
    (s = 79 / 280 ∧ 10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n)

end Erdos361.Reciprocal
