module

public import Erdos361.Exact.EighthPlateauData
public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.UpperBound.General.Labels

/-! # Equality at the switch to the order-five rise -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- An extremal profile at the right endpoint of the plateau. -/
structure EighthJoinData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hm : P (23 / 60) = 1 / 12

/-- The zero class of order thirteen has full limiting mass. -/
def EighthJoinThirteen (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  (∀ᶠ n in U, ¬ 13 ∣ n) ∧
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (23 / 60) 13 μ lam ∧ μ 0 = 23 / 60

/-- The three zero-class tails excluded outside the modular alternative. -/
def EighthJoinFree (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  (¬ LabelTail U S 8 0 (7 / 20)) ∧ (¬ LabelTail U S 9 0 (7 / 20)) ∧
    (¬ LabelTail U S 13 0 (2 / 15))

/-- Both plateau shapes, the first band of order five and the modular alternative. -/
def EighthJoinShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  EighthPlateauShape P ∨ P (1 / 5) - P (1 / 6) = 1 / 30 ∨ EighthJoinThirteen U S

/-- The finite density alternatives for the short prefix. -/
def EighthJoinDense (K N n : ℕ) (A : Finset ℕ) : Prop :=
  K * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨
  K * (Ioc (n / 9) (n / 8) \ A).card ≤ n ∨
  K * (Ioc (n / 6) (n / 5) \ A).card ≤ n ∨
  (¬ 13 ∣ n ∧ K * (multiplesInInterval N 13 \ A).card ≤ n)

end Erdos361.Reciprocal
