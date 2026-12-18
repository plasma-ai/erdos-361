module

public import Erdos361.Exact.TenSideData
public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer
public import Erdos361.Exact.FinalSwitchFloors
public import Erdos361.Exact.TriangularEstimate

/-! # Competing counts between three tenths and eleven thirty-sixths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Moving cutoffs can approach a tie from either side. Keep both
constructions at the tie until the actual integer cutoff is known. -/
noncomputable def tenSideChoose (s l : ℝ) (B R : ℕ) : ℕ :=
  if s < l then B else if l < s then R else max B R

/-- Lower bounds on the short prefix from the available constructions.
The allowance in the order-thirteen bound covers both roundings. -/
def TenSideNeed (s l : ℝ) (d N n : ℕ) (A : Finset ℕ) : Prop :=
  (s ≤ l → 3 * n / 55 ≤ A.card) ∧
    (l ≤ s → if d = 4620 then 4 * N ≤ 13 * A.card + 6 * (n / 12) + 300
      else N - n / 4 ≤ A.card)

/-- A competitive prefix fills the first band, the multiples of
thirteen or the terminal interval up to the indicated tolerance. -/
def TenSideDense (s l : ℝ) (d N n : ℕ) (A : Finset ℕ) : Prop :=
  (s ≤ l ∧ 10 ^ 12 * (Ioc (n / 11) (n / 10) \ A).card ≤ n) ∨
    (l ≤ s ∧ if d = 4620 then 10 ^ 12 * ((multiplesInInterval N 13 \ A).card + 1) ≤ n / 12
      else 100000 * (Ioc (n / 4) N \ A).card ≤ n)

end Erdos361.Reciprocal
