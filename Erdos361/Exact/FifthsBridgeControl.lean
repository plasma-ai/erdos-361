module

public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalSwitchFloors

/-! # The three shapes between two fifths and three sevenths -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- Predicted prefix density. The order-eleven construction is available
only when the target is nonzero modulo eleven. -/
noncomputable def fifthsBridgeMass (s : ℝ) (n : ℕ) : ℝ :=
  if 11 ∣ n then max (1 / 10) (s - 9 / 28)
  else max (max (1 / 10) (s - 9 / 28)) ((5 * s - 1) / 11)

def FifthsBridgeCompetitive (s : ℝ) (n : ℕ) (C : Finset ℕ) : Prop :=
  fifthsBridgeMass s n * n ≤ (C.card : ℝ) + 20

/-- Ties allow either shape before applying the finite counting bounds. -/
def FifthsBridgeShapes (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (s : ℝ) : Prop :=
  (P (1 / 5) - P (1 / 6) = 1 / 30) ∨
  (59 / 140 ≤ s ∧ P (1 / 7) - P (1 / 8) = 1 / 56) ∨
  ((∀ᶠ n in U, ¬ 11 ∣ n) ∧ 21 / 50 ≤ s ∧
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s)

def FifthsBridgeControl (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → (∀ᶠ n in U, fifthsBridgeMass s n = m) → m ≤ P s →
    P s = m ∧ FifthsBridgeShapes U S P s

def FifthsBridgeDense (s : ℝ) (n N K : ℕ) (C : Finset ℕ) : Prop :=
  (K * (Ioc (n / 6) (n / 5) \ C).card ≤ n) ∨
  (59 / 140 ≤ s ∧ K * (Ioc (n / 8) (n / 7) \ C).card ≤ n) ∨
  (¬ 11 ∣ n ∧ 21 / 50 ≤ s ∧ K * (multiplesInInterval N 11 \ C).card ≤ n)

end Erdos361.Reciprocal
