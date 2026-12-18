module

public import Erdos361.Exact.FourthTableDefs
public import Erdos361.Exact.FinalTransfer
public import Erdos361.Exact.FifthNine

/-! # Finite conditions for the fourth-band transfer -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both real floor conventions place the short prefix in this range. -/
structure FourthRange (p : ℕ) (s l b : ℝ) (N n : ℕ) : Prop where
  hd : FourthClass p l b n
  hn : 10 ^ 24 ≤ n
  hl : (N : ℝ) ≤ s * n
  hu : s * n ≤ N + 1
  lower : n / 5 ≤ N
  upper : 4 * N ≤ n

/-- A competitive prefix has at least the leading count of every
available construction. The last allowance covers the ramp floors. -/
def FourthNeed (p : ℕ) (s l b : ℝ) (N n : ℕ) (A : Finset ℕ) : Prop :=
  (s ≤ l → n / 30 ≤ A.card) ∧
  (b ≤ s → N - n / 5 ≤ A.card) ∧
  (l < s → s < b → 3 * N ≤ p * A.card + 3 * (n / (p - 1)) + 200)

/-- The two exceptional residue patterns are needed only at the common endpoint. -/
def FourthDense (p : ℕ) (s l b : ℝ) (N n : ℕ) (A : Finset ℕ) : Prop :=
  (s ≤ l ∧ 10 ^ 18 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) ∨
  (2 / 9 ≤ s ∧ s ≤ l ∧ 10 ^ 18 * (Ioc (n / 10) (n / 9) \ A).card ≤ n) ∨
  (b ≤ s ∧ 100000000 * ((Ioc (n / 5) N \ A).card + 1) ≤ n) ∨
  (l ≤ s ∧ s ≤ b ∧ p ≠ 9 ∧ 10 ^ 18 * (multiplesInInterval N p \ A).card ≤ n) ∨
  (p = 9 ∧ s = 7 / 30 ∧ 10 ^ 18 * ((Ioc (n / 6) N).filter (fun x => x % 2 = 1) \ A).card ≤ n) ∨
  (p = 9 ∧ s = 7 / 30 ∧ FifthNineDense A N n)

end Erdos361.Reciprocal
