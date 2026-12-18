module

public import Erdos361.Exact.FourTransfer
public import Erdos361.Exact.SevenEndpointTransfer

/-!
# The competing profiles at two fifths

At the common limiting value, retain enough information to apply
the finite counts for the two bands, order four and order seven.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

def FifthsProfile : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → P (2 / 5) = 1 / 10 →
    P (1 / 5) - P (1 / 6) = 1 / 30 ∨
    (1 / 16 ≤ P (1 / 4) ∧ (∀ᶠ n in U, ¬ 4 ∣ n)) ∨
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (11 / 24) 7 μ lam ∧ μ 0 = 11 / 24

def FifthsDense (n N K : ℕ) (A : Finset ℕ) : Prop :=
  K * (Ioc (n / 6) (n / 5) \ A).card ≤ n ∨
    (¬ 4 ∣ n ∧ FourDense N n A) ∨
    1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n

end Erdos361.Reciprocal
