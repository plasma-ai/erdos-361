module

public import Erdos361.UpperBound.Anchors.A15.TripledQuotient
public import Erdos361.UpperBound.Shared.Statements
public import Erdos361.UpperBound.Shared.Window

/-! # Pair estimates at the end of the order-ten plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.TenSideLowest

open Shared A15

def EightGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ 19 / 440 → P (67 / 220) = 3 / 55 →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ T V : ℕ, T ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      V ≤ ⌊67 / 220 * (n : ℝ)⌋₊ → 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) 8 T V →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) V).card : ℝ) ≤
        (1791 / 5000 + η) * leastPositive (S n)

def FiniteTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ 19 / 440 → P (67 / 220) = 3 / 55 →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ u v : ℕ, u ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      v ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      3 * (u + v) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) v).card : ℝ) ≤
        (1791 / 5000 + η) * leastPositive (S n)

/-- Doubled pairs for the first two multiples of the minimum. -/
def Doubled (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ {p : ℕ} {u v : ℝ}, (p = 1 ∨ p = 2) → 0 ≤ u → 0 ≤ v → u ≤ 67 / 220 → v ≤ 67 / 220 →
    2 * (u + v) ≤ 1 + p * a → windowMass P (p * a) u + windowMass P (p * a) v ≤ p * a / 2

/-- The limiting pair estimate used by the lower mesh. -/
def Tripled (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ≤ 67 / 220 → v ≤ 67 / 220 →
    3 * (u + v) ≤ 1 + a → windowMass P a u + windowMass P a v ≤ (24 / 67) * a

end Erdos361.Reciprocal.TenSideLowest
