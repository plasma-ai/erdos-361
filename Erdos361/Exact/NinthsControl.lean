module

public import Erdos361.Exact.FourTransfer
public import Erdos361.Exact.FinalLabelTransfer

/-! # The endpoint classification needed on multiples of 210 -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- The interval, the first of four bands, or one of two modular
patterns at the last point of the quarter bound. -/
def NinthsProfile : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → P (4 / 9) = 1 / 9 →
    P (1 / 3) = 0 ∨ P (1 / 9) - P (1 / 10) = 1 / 90 ∨
    (1 / 16 ≤ P (1 / 4) ∧ (∀ᶠ n in U, ¬ 4 ∣ n)) ∨
    ((∀ᶠ n in U, ¬ 11 ∣ n) ∧
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (4 / 9) 11 μ lam ∧ μ 0 = 4 / 9)

def NinthsDense (n T : ℕ) (A : Finset ℕ) : Prop :=
  10 ^ 16 * (Ioc (n / 3) T \ A).card ≤ n ∨
    10 ^ 16 * (Ioc (n / 10) (n / 9) \ A).card ≤ n ∨
    (¬ 4 ∣ n ∧ FourDense T n A) ∨
    (¬ 11 ∣ n ∧ 10 ^ 16 * (multiplesInInterval T 11 \ A).card ≤ n)

end Erdos361.Reciprocal
