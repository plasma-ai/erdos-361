module

public import Erdos361.UpperBound.General.Labels

/-! # The three possible profiles between three tenths and eleven thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- For the class divisible by 4620 the first band and the multiples of
thirteen can both attain the profile bound at 133/440. -/
def TenSideFree (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → max (3 / 55) ((4 * s - 1 / 2) / 13) ≤ P s →
    P s = max (3 / 55) ((4 * s - 1 / 2) / 13) ∧
      (s ≤ 133 / 440 ∧ P (1 / 10) - P (1 / 11) = 1 / 110 ∨
        133 / 440 ≤ s ∧ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s)

/-- On multiples of 60060 the terminal interval ties the bands at 67/220. -/
def TenSideDiv (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → max (3 / 55) (s - 1 / 4) ≤ P s →
    P s = max (3 / 55) (s - 1 / 4) ∧
      (s ≤ 67 / 220 ∧ P (1 / 10) - P (1 / 11) = 1 / 110 ∨
        67 / 220 ≤ s ∧ P (1 / 4) = 0)

end Erdos361.Reciprocal
