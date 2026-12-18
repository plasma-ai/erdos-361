module

public import Erdos361.UpperBound.General.SaturatedPair
public import Erdos361.UpperBound.General.Windows

/-! # Profiles attaining the quarter bound at four ninths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

structure NinthsData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hm : P (4 / 9) = 1 / 9

/-- A saturated odd quotient must have order eleven and a full zero class. -/
def NinthsOdd (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (a : ℝ) : Prop :=
  ∀ {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}, Odd e → 0 ∈ C →
    2 * C.card + 1 = e → b ∉ C + C → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ c ∈ C, LabelTail U S e c (4 / 9)) →
    a = 0 ∧ (∀ᶠ n in U, ¬ 11 ∣ n) ∧
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (4 / 9) 11 μ lam ∧ μ 0 = 4 / 9

/-- The pair estimate holds at every positive period of the monoid. -/
def NinthsCap (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ {y : ℕ → ℕ} {b : ℝ}, IsActualPeriod U S y b →
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + b → u + v - 3 * b / 2 ≤ 4 / 9 →
      windowMass P b u + windowMass P b v ≤ b / 2

end Erdos361.Reciprocal
