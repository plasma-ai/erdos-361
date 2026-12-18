module

public import Erdos361.UpperBound.General.Labels

/-! # Equality cases on the fourth band for multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two prime ramps and the single join. The order at the
single join denotes the extra residue pattern modulo nine. -/
def FourthCase (U : Ultrafilter ℕ) (p : ℕ) (l b : ℝ) : Prop :=
  (p = 11 ∧ l = 2 / 9 ∧ b = 19 / 80 ∧ ∀ᶠ n in U, ¬ 11 ∣ n) ∨
  (p = 13 ∧ l = 41 / 180 ∧ b = 47 / 200 ∧ ∀ᶠ n in U, 4620 ∣ n ∧ ¬ 13 ∣ n) ∨
  (p = 9 ∧ l = 7 / 30 ∧ b = 7 / 30 ∧ ∀ᶠ n in U, 60060 ∣ n)

/-- The leading term divided by the target, after removing the
complementary pairs on the reflected side. -/
noncomputable def fourthProfileMass (s : ℝ) (p : ℕ) (l b : ℝ) : ℝ :=
  if s < l then 1 / 30 else if b < s then s - 1 / 5 else
    if p = 9 then 1 / 30 else (3 * s - 3 / ((p : ℝ) - 1)) / p

/-- The four possible large-minimum profiles at the common join. -/
def FourthJoinShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  P (1 / 5) - P (1 / 6) = 1 / 30 ∨
  P (7 / 30) - P (1 / 5) = 1 / 30 ∨
  (∃ μ lam : ZMod 2 → ℝ, LabelProfile U S (7 / 30) 2 μ lam ∧
    μ 1 = 7 / 30 - 1 / 6 ∧ lam 1 = 1 / 6) ∨
  (P (1 / 9) - P (1 / 10) = 1 / 90 ∧ P (2 / 9) - P (1 / 5) = 1 / 45)

/-- The density conclusions needed by the finite counts. -/
def FourthProfileShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (s : ℝ) (p : ℕ) (l b : ℝ) : Prop :=
  (s ≤ l ∧ P (1 / 5) - P (1 / 6) = 1 / 30) ∨
  (2 / 9 ≤ s ∧ s ≤ l ∧ P (1 / 9) - P (1 / 10) = 1 / 90) ∨
  (b ≤ s ∧ P s - P (1 / 5) = s - 1 / 5) ∨
  (l ≤ s ∧ s ≤ b ∧ p ≠ 9 ∧ ∃ μ lam : ZMod p → ℝ, LabelProfile U S s p μ lam ∧ μ 0 = s) ∨
  (p = 9 ∧ s = 7 / 30 ∧ ∃ μ lam : ZMod 2 → ℝ,
    LabelProfile U S s 2 μ lam ∧ μ 1 = s - 1 / 6 ∧ lam 1 = 1 / 6) ∨
  (p = 9 ∧ s = 7 / 30 ∧ ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S s 9 μ lam ∧ μ 0 = s ∧
    ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
      μ r = s - 1 / 6 ∧ lam r = 1 / 6)

/-- A competitive prefix reaches the leading term and has one of the
specified shapes. Both alternatives are retained at each switch. -/
def FourthProfile (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ} {l b : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) → 0 ≤ a →
    FourthCase U p l b → fourthProfileMass s p l b ≤ P s →
    P s = fourthProfileMass s p l b ∧ FourthProfileShape U S P s p l b

end Erdos361.Reciprocal
