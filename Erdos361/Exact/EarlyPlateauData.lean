module

public import Erdos361.Exact.SevenFinite
public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.UpperBound.General.Labels

/-! # The first plateau and its order-seven endpoint -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The interval above one fifth is full, or at the endpoint
the multiples of seven have full relative density. -/
def EarlyPlateauShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (s : ℝ) : Prop :=
  P (1 / 4) - P (1 / 5) = 1 / 20 ∨
    (s = 31 / 120 ∧ ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s)

/-- The corresponding finite alternatives for a competitive prefix. -/
def EarlyPlateauDense (s : ℝ) (N n : ℕ) (A : Finset ℕ) : Prop :=
  10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n ∨
    (s = 31 / 120 ∧ 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n)

end Erdos361.Reciprocal
