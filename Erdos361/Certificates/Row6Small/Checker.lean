module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.Certificates.Row6Short.Checker

/-! # The exact checker for the row 6 small-scale cells

A cell is a closed interval `[lo, hi]` of least scales `a`, an offset `τ(a) = t0 + t1 a` and
weighted rows in the values of `P` at the grid points `(τ - j a)₊` and the top points
`(s - j a)₊`, at `s = 37/84`.
Moving a point down by `p a` gives the window `Z(x) = P(x) - P(x - p a)` of the actual period
`p a`. The rows are the Lev prefix `P(x) ≤ G(x)`, the bound `P(x) ≤ (x - a)₊` below the least
scale, monotonicity, the single window `Z(x) ≤ p a/2`, the Lipschitz window `Z(x) ≤ a`, window
monotonicity, the truncated pair cap `Z(x) + Z(y) ≤ p a/2` of a class, and the shell
`P(s) - P(τ) ≤ (s - τ)₊`. The checker confirms each row's conditions at both ends of the cell,
the dual loads, and the costs at both ends. The conditions are affine or convex in `a`, and every
right side is convex, so the ends control the cell. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

open Row6PairCap (smallClasses)
open Row6Short (cutoff bound prefixQ)

/-- A point of a cell. -/
inductive Pt where
  /-- The grid point `(τ(a) - j a)₊`. -/
  | grid (j : ℕ)
  /-- The top point `(s - j a)₊`. -/
  | top (j : ℕ)

/-- The point `p a` lower. -/
def Pt.shift (p : ℕ) : Pt → Pt
  | .grid j => .grid (j + p)
  | .top j => .top (j + p)

/-- The index of a point. -/
def Pt.index : Pt → ℕ
  | .grid j => j
  | .top j => j

/-- The code of a point: `2 j` for a grid point and `2 j + 1` for a top point. -/
def Pt.code : Pt → ℕ
  | .grid j => 2 * j
  | .top j => 2 * j + 1

/-- A row of a small-scale cell. -/
inductive Row where
  /-- `P(x) ≤ G(x)`. -/
  | lev (x : Pt)
  /-- `P(x) ≤ (x - a)₊`. -/
  | pos (x : Pt)
  /-- `P(x) ≤ P(y)`, for `x ≤ y`. -/
  | mono (x y : Pt)
  /-- `Z(x) ≤ p a/2` at the period `p a`, for `2x ≤ 1 + p a`. -/
  | half (p : ℕ) (x : Pt)
  /-- `Z(x) ≤ a` at the period `a`. -/
  | one (x : Pt)
  /-- `Z(x) ≤ Z(y)` at the period `p a`, for `x ≤ y`. -/
  | window (p : ℕ) (x y : Pt)
  /-- `Z(x) + Z(y) ≤ p a/2` at the period `p a`, by the pair cap of the class `k`. -/
  | pair (p : ℕ) (x y : Pt) (k : ℕ)
  /-- `P(s) - P(τ) ≤ (s - τ)₊`. -/
  | shell

/-- A row and its nonnegative multiplier. -/
abbrev WeightedRow := Row × NQ

/-- A closed scale interval and its dual certificate. -/
structure Cell where
  /-- Left endpoint. -/
  lo : NQ
  /-- Right endpoint. -/
  hi : NQ
  /-- The constant term of the offset. -/
  t0 : NQ
  /-- The slope of the offset. -/
  t1 : NQ
  /-- The last checked grid index. -/
  size : ℕ
  /-- The last checked top index. -/
  tops : ℕ
  /-- The weighted rows. -/
  rows : List WeightedRow

/-- The offset `τ(a) = t0 + t1 a`. -/
def offset (c : Cell) (a : NQ) : NQ := NQ.add c.t0 (NQ.mul c.t1 a)

/-- The anchor of a point: the offset for the grid and the cutoff for the top. -/
def anchor (c : Cell) (a : NQ) : Pt → NQ
  | .grid _ => offset c a
  | .top _ => cutoff

/-- The truncated value `(anchor - j a)₊` of a point at the scale `a`. -/
def value (c : Cell) (a : NQ) (x : Pt) : NQ := NQ.tsub (anchor c a x) (NQ.nsmul x.index a)

/-- `x ≤ y` before truncation at the scale `a`. -/
def belowAt (c : Cell) (a : NQ) (x y : Pt) : Bool :=
  NQ.le (NQ.add (anchor c a x) (NQ.nsmul y.index a)) (NQ.add (anchor c a y) (NQ.nsmul x.index a))

/-- The single-window budget `2x ≤ 1 + p a` at the scale `a`. -/
def halfOK (c : Cell) (a : NQ) (p : ℕ) (x : Pt) : Bool :=
  NQ.le (NQ.nsmul 2 (value c a x)) (NQ.add (NQ.ofNat 1) (NQ.nsmul p a))

/-- The pair budget `x + y ≤ min((1 + p a)/2, C + 3 p a/2)` at the scale `a`. -/
def budgetOK (c : Cell) (a : NQ) (p : ℕ) (x y : Pt) (C : NQ) : Bool :=
  NQ.le (NQ.add (value c a x) (value c a y))
    (NQ.min (NQ.divNat (NQ.add (NQ.ofNat 1) (NQ.nsmul p a)) 2)
      (NQ.add C (NQ.divNat (NQ.nsmul (Nat.mul 3 p) a) 2)))

/-- A row is valid on the cell: its order and budget conditions hold at both ends, and a pair
row has a listed class whose least scale is at most `lo`, at a period below one. -/
def rowOK (c : Cell) : Row → Bool
  | .mono x y => belowAt c c.lo x y && belowAt c c.hi x y
  | .window p x y => Nat.ble 1 p && belowAt c c.lo x y && belowAt c c.hi x y
  | .half p x => Nat.ble 1 p && halfOK c c.lo p x && halfOK c c.hi p x
  | .pair p x y k =>
    match smallClasses[k]? with
    | some (l, C) => Nat.ble 1 p && NQ.lt (NQ.nsmul p c.hi) (NQ.ofNat 1) && NQ.le l c.lo &&
        budgetOK c c.lo p x y C && budgetOK c c.hi p x y C
    | none => false
  | _ => true

/-- The right side of a row at the scale `a`. -/
def rhs (c : Cell) (a : NQ) : Row → NQ
  | .lev x => prefixQ (value c a x)
  | .pos x => NQ.tsub (value c a x) a
  | .mono _ _ => NQ.ofNat 0
  | .half p _ => NQ.divNat (NQ.nsmul p a) 2
  | .one _ => a
  | .window _ _ _ => NQ.ofNat 0
  | .pair p _ _ _ => NQ.divNat (NQ.nsmul p a) 2
  | .shell => NQ.tsub cutoff (offset c a)

/-- The points a row adds. -/
def Row.plus : Row → List Pt
  | .lev x => [x]
  | .pos x => [x]
  | .mono x _ => [x]
  | .half _ x => [x]
  | .one x => [x]
  | .window p x y => [x, y.shift p]
  | .pair _ x y _ => [x, y]
  | .shell => [.top 0]

/-- The points a row subtracts. -/
def Row.minus : Row → List Pt
  | .lev _ => []
  | .pos _ => []
  | .mono _ y => [y]
  | .half p x => [x.shift p]
  | .one x => [x.shift 1]
  | .window p x y => [x.shift p, y]
  | .pair p x y _ => [x.shift p, y.shift p]
  | .shell => [.grid 0]

/-- The grid vanishes past the last checked index: `(τ - (size + 1) a)₊ ≤ a` at both ends. -/
def zeroOK (c : Cell) : Bool :=
  NQ.le (value c c.lo (.grid (Nat.succ c.size))) c.lo &&
    NQ.le (value c c.hi (.grid (Nat.succ c.size))) c.hi

/-- A point a row may use: a checked point, or a grid point where the grid vanishes. -/
def pointOK (c : Cell) : Pt → Bool
  | .grid j => Nat.ble j c.size || zeroOK c
  | .top j => Nat.ble j c.tops

/-- Add per-row rational quantities. -/
def sum (f : WeightedRow → NQ) : List WeightedRow → NQ
  | [] => NQ.ofNat 0
  | r :: rows => NQ.add (f r) (sum f rows)

/-- The dual load of the added or subtracted points at the point with code `n`. -/
def load (points : Row → List Pt) (rows : List WeightedRow) (n : ℕ) : NQ :=
  sum (fun (r, w) => NQ.nsmul (((points r).map Pt.code).count n) w) rows

/-- The load at a checked point: at least one at `top 0`, whose code is one, and nonnegative
elsewhere. -/
def loadOK (rows : List WeightedRow) (x : Pt) : Bool :=
  NQ.le (NQ.add (cond (Nat.beq x.code 1) (NQ.ofNat 1) (NQ.ofNat 0)) (load Row.minus rows x.code))
    (load Row.plus rows x.code)

/-- The weighted cost at the scale `a`. -/
def cost (c : Cell) (a : NQ) (rows : List WeightedRow) : NQ :=
  sum (fun (r, w) => NQ.mul w (rhs c a r)) rows

/-- Check a cell: an increasing interval, valid rows on usable points, the loads at the checked
points, and both end costs at most `3/28`. -/
def cellOK (c : Cell) : Bool :=
  NQ.lt c.lo c.hi &&
  c.rows.all (fun (r, _) => rowOK c r && (r.plus ++ r.minus).all (pointOK c)) &&
  (List.range (Nat.succ c.size)).all (fun j => loadOK c.rows (.grid j)) &&
  (List.range (Nat.succ c.tops)).all (fun j => loadOK c.rows (.top j)) &&
  NQ.le (cost c c.lo c.rows) bound && NQ.le (cost c c.hi c.rows) bound

/-- Check that consecutive cells start at `reach` and end at `1/24`. -/
def chainOK : NQ → List Cell → Bool
  | reach, [] => NQ.le (NQ.ofFrac 1 24) reach && NQ.le reach (NQ.ofFrac 1 24)
  | reach, c :: cs => NQ.le c.lo reach && NQ.le reach c.lo && chainOK c.hi cs

end Erdos361.Certificates.Row6Small
