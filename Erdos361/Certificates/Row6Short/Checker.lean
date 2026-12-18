module

public import Erdos361.Certificates.Kernel

/-! # The exact checker for the row 6 short-period cells

A cell is a closed interval `[lo, hi]` of period scales `Y`, a grid size and weighted rows in the
values `P_j = P(s - j Y)` at `s = 37/84`. They include the Lev prefix row `P_j ≤ G(t_j)`,
the site row `P_j ≤ (t_j)₊` and the pair row `P_i - P_{i+p} + P_k - P_{k+p} ≤ p Y/2` at the period
`p Y`. The checker confirms the pair budgets and the weighted costs at both ends of the cell,
the dual loads on the grid, and that the grid passes the cutoff. Every right side is convex in
`Y`, so the ends control the cell. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Short

/-- A row of a short-period cell. -/
inductive Row where
  /-- `P_j ≤ G(t_j)`. -/
  | lev (j : ℕ)
  /-- `P_j ≤ (t_j)₊`. -/
  | site (j : ℕ)
  /-- `P_i - P_{i+p} + P_k - P_{k+p} ≤ p Y/2`. -/
  | pair (p i k : ℕ)

/-- A row and its nonnegative multiplier. -/
abbrev WeightedRow := Row × NQ

/-- A closed scale interval and its dual certificate. -/
structure Cell where
  /-- Left endpoint. -/
  lo : NQ
  /-- Right endpoint. -/
  hi : NQ
  /-- The last grid index. -/
  size : ℕ
  /-- The weighted rows. -/
  rows : List WeightedRow

/-- The row 6 cutoff `37/84`. -/
def cutoff : NQ := ⟨37, 83⟩

/-- The row 6 bound `3/28`. -/
def bound : NQ := ⟨3, 27⟩

/-- The truncated grid point `(s - j Y)₊`. -/
def gridPoint (Y : NQ) (j : ℕ) : NQ := NQ.tsub cutoff (NQ.nsmul j Y)

/-- The Lev bound `L(t, C) = (2t - C/(k+1))/(k+2)` at `k = ⌊C/t⌋`, which is zero at `t = 0`. -/
def levQ (t C : NQ) : NQ :=
  let k := NQ.floorNat (NQ.div C t)
  NQ.divNat (NQ.tsub (NQ.nsmul 2 t) (NQ.divNat C (Nat.succ k))) (Nat.succ (Nat.succ k))

/-- The prefix bound `G(t) = max(L(t,1), t/16, L(t,5/42)/8, L(t,19/84)/9, t/13)`. -/
def prefixQ (t : NQ) : NQ :=
  NQ.max (NQ.max (levQ t (NQ.ofNat 1)) (NQ.divNat t 16))
    (NQ.max (NQ.divNat (levQ t ⟨5, 41⟩) 8)
      (NQ.max (NQ.divNat (levQ t ⟨19, 83⟩) 9) (NQ.divNat (levQ t (NQ.ofNat 0)) 13)))

/-- The right side of a row at the scale `Y`. -/
def rhs (Y : NQ) : Row → NQ
  | .lev j => prefixQ (gridPoint Y j)
  | .site j => gridPoint Y j
  | .pair p _ _ => NQ.divNat (NQ.nsmul p Y) 2

/-- The pair budget `(t_i)₊ + (t_k)₊ ≤ min((1 + pY)/2, s + 3pY/2)` at the scale `Y`. -/
def budgetOK (Y : NQ) (p i k : ℕ) : Bool :=
  NQ.le (NQ.add (gridPoint Y i) (gridPoint Y k))
    (NQ.min (NQ.divNat (NQ.add (NQ.ofNat 1) (NQ.nsmul p Y)) 2)
      (NQ.add cutoff (NQ.divNat (NQ.nsmul (Nat.mul 3 p) Y) 2)))

/-- A row is valid on the cell: a pair row has a positive period below one and fits both
budgets. -/
def rowOK (lo hi : NQ) : Row → Bool
  | .pair p i k => Nat.ble 1 p && NQ.lt (NQ.nsmul p hi) (NQ.ofNat 1) && budgetOK lo p i k &&
      budgetOK hi p i k
  | _ => true

/-- The grid indices a row adds. -/
def Row.plus : Row → List ℕ
  | .lev j => [j]
  | .site j => [j]
  | .pair _ i k => [i, k]

/-- The grid indices a row subtracts. -/
def Row.minus : Row → List ℕ
  | .pair p i k => [i + p, k + p]
  | _ => []

/-- Add per-row rational quantities. -/
def sum (f : WeightedRow → NQ) : List WeightedRow → NQ
  | [] => NQ.ofNat 0
  | r :: rows => NQ.add (f r) (sum f rows)

/-- The dual load of the added or subtracted indices at a grid index. -/
def load (indices : Row → List ℕ) (rows : List WeightedRow) (j : ℕ) : NQ :=
  sum (fun (r, w) => NQ.nsmul ((indices r).count j) w) rows

/-- The weighted cost at the scale `Y`. -/
def cost (Y : NQ) (rows : List WeightedRow) : NQ :=
  sum (fun (r, w) => NQ.mul w (rhs Y r)) rows

/-- Check a cell: an increasing interval whose grid passes the cutoff, valid rows, load at least
one at index zero and nonnegative elsewhere, and both end costs at most `3/28`. -/
def cellOK (c : Cell) : Bool :=
  NQ.lt c.lo c.hi && NQ.le cutoff (NQ.nsmul (Nat.succ c.size) c.lo) &&
  c.rows.all (fun (r, _) => rowOK c.lo c.hi r) &&
  (List.range (Nat.succ c.size)).all (fun j =>
    NQ.le (NQ.add (cond (Nat.beq j 0) (NQ.ofNat 1) (NQ.ofNat 0)) (load Row.minus c.rows j))
      (load Row.plus c.rows j)) &&
  NQ.le (cost c.lo c.rows) bound && NQ.le (cost c.hi c.rows) bound

/-- Check that consecutive cells start at `reach` and end at `1/100`. -/
def chainOK : NQ → List Cell → Bool
  | reach, [] => NQ.le (NQ.ofFrac 1 100) reach && NQ.le reach (NQ.ofFrac 1 100)
  | reach, c :: cs => NQ.le c.lo reach && NQ.le reach c.lo && chainOK c.hi cs

end Erdos361.Certificates.Row6Short
