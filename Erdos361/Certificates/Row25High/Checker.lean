module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.GetD

/-! # The exact duals for Row 25 High

A cell carries a direct dual, a split on the order of one
mixed word, or a split on the Lev type of one donor. Each leaf checks
its nonnegative multipliers, coordinate loads, and rational cost.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- The hypotheses used for an inequality in a High dual. -/
inductive Rule where
  | host (i : ℕ)
  | top
  | pad (i : ℕ)
  | pure (i period target slots : ℕ) (trim : ℚ)
  | fivefold
  | sevenfold
  | adjacentSixfold
  | trimmedSecond
  | mixed (word : List ℕ) (ratios : List ℚ) (half : Bool)
  | donor (i : ℕ)
  | donorLow (i : ℕ)
  | donorType (i step parameter : ℕ)
  | short (word : List ℕ)
  | growing (word : List ℕ) (half : Bool)
  | donorWord (i step parameter : ℕ) (word allocation : List ℕ) (half : Bool)

/-- A constraint together with its dual multiplier. -/
structure Row where
  rule : Rule
  coefficients : List ℤ
  cap : ℚ
  weight : ℚ

abbrev Dual := List Row

/-- The coefficient on window `i`. -/
def Row.coefficient (r : Row) (i : ℕ) : ℤ :=
  r.coefficients.getD i 0

/-- The load on window `i` in a dual. -/
def Dual.load (rows : Dual) (i : ℕ) : ℚ :=
  (rows.map fun r => r.weight * (r.coefficient i : ℚ)).sum

/-- The weighted cost of the dual. -/
def Dual.cost (rows : Dual) : ℚ :=
  (rows.map fun r => r.weight * r.cap).sum

/-- A dual has a nonnegative multiplier for every row, load at least one on
every window, and total cost at most the goal. -/
def dualOK (rows : Dual) (size : ℕ) (goal : ℚ) : Bool :=
  rows.all (fun r => decide (r.coefficients.length = size ∧ 0 ≤ r.weight)) &&
    (List.range size).all (fun i => decide (1 ≤ rows.load i)) &&
    decide (rows.cost ≤ goal)

/-- A branch may use a direct dual or split on a single mixed word. -/
inductive Branch where
  | direct (rows : Dual)
  | pair (word : List ℕ) (bounded growing : Dual)

/-- A cell may also split on the type of a donor prefix. -/
inductive Proof where
  | empty
  | branch (proof : Branch)
  | donor (i : ℕ) (narrow : Branch) (types : List (ℕ × ℕ × Branch))

/-- A cell has a cutoff interval and a ratio interval clipped at scale one tenth. -/
structure Cell where
  sLo : ℚ
  sHi : ℚ
  zLo : ℚ
  zHi : ℚ
  size : ℕ
  proof : Proof

/-- The row bound at the least cutoff of the cell. -/
def Cell.goal (c : Cell) : ℚ :=
  (3 * c.sLo - 1 / 4) / 13

/-- All positive pairs with product at most seven, in order of step and parameter. -/
def donorTypes : List (ℕ × ℕ) :=
  (List.range' 1 7).flatMap fun d => (List.range' 1 (7 / d)).map fun k => (d, k)

/-- Check the dual of each leaf of a branch. -/
def branchOK (size : ℕ) (goal : ℚ) : Branch → Bool
  | .direct rows => dualOK rows size goal
  | .pair word bounded growing => decide (word.length = size) &&
      dualOK bounded size goal && dualOK growing size goal

/-- Check the cell geometry and all the branches of the exact dual calculation. -/
def Cell.valid (c : Cell) : Bool :=
  decide (41 / 180 ≤ c.sLo ∧ c.sLo < c.sHi ∧ c.sHi ≤ 47 / 200 ∧ c.zLo < c.zHi) &&
  decide ((c.size = 3 ∧ 1 / 4 ≤ c.zLo ∧ c.zHi ≤ 1 / 3) ∨
    (c.size = 2 ∧ 1 / 3 ≤ c.zLo ∧ c.zHi ≤ 11 / 25) ∨
    (c.size = 4 ∧ 1 / 5 ≤ c.zLo ∧ c.zHi ≤ 1 / 4)) &&
  match c.proof with
  | .empty => decide (1 / 10 ≤ c.sLo * c.zLo)
  | .branch proof => branchOK c.size c.goal proof
  | .donor i narrow cases => decide (i < c.size) && branchOK c.size c.goal narrow &&
      decide (cases.map (fun r => (r.1, r.2.1)) = donorTypes) &&
      cases.all (fun r => branchOK c.size c.goal r.2.2)

end Erdos361.Certificates.Row25High
