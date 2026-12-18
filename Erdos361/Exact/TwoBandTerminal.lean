module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows

/-! # Equality at the two endpoints of the plateau above two sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The terminal cutoff depends on divisibility by eleven. -/
structure TwoBandTerminal (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a B : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hB : (B = 83 / 280 ∧ ∀ᶠ n in U, ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ ∀ᶠ n in U, 11 ∣ n)
  hm : P B = 3 / 56

/-- In the interior only the two bands of order seven can occur.
The alternatives at the two endpoints give a full zero class
modulo eleven or the full first band of order ten. -/
def TwoBandProfile (s B : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) → 0 ≤ a →
    ((B = 83 / 280 ∧ ∀ᶠ n in U, ¬ 11 ∣ n) ∨ (B = 921 / 3080 ∧ ∀ᶠ n in U, 11 ∣ n)) →
    3 / 56 ≤ P s → P s = 3 / 56 ∧
      (P (1 / 7) - P (1 / 8) = 1 / 56 ∨
        (s = 83 / 280 ∧ B = s ∧ ∃ μ lam : ZMod 11 → ℝ,
          LabelProfile U S s 11 μ lam ∧ μ 0 = s) ∨
        (s = 921 / 3080 ∧ B = s ∧ P (1 / 10) - P (1 / 11) = 1 / 110))

end Erdos361.Reciprocal
