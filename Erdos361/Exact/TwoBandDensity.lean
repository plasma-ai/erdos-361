module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer

/-! # The three possible dense sets above two sevenths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Only the endpoint cutoffs can use the two competing constructions. -/
def TwoBandDense (s : ℝ) (N n : ℕ) (A : Finset ℕ) : Prop :=
  10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n ∨
    (s = 83 / 280 ∧ ¬ 11 ∣ n ∧
      10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) + N ≤ 3 * (n / 10)) ∨
    (s = 921 / 3080 ∧ 11 ∣ n ∧ 10 ^ 12 * (Ioc (n / 11) (n / 10) \ A).card ≤ n)

end Erdos361.Reciprocal
