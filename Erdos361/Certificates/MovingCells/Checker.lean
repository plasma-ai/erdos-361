module

public import Erdos361.Certificates.Kernel

/-!
# Dual cells at a moving cutoff

A cell is a rectangle `[s0, s1] × [a0, a1]` of cutoffs and minimum scales with weighted rows
over `bins` columns, the window masses through `s, s - a, …`. Each row has signed integer
coefficients and a cost at each of the four corners; it is meant to hold at an interior point
with the bilinear interpolation of its corner costs, which is the row's own right side when that
is affine and an upper bound when it is convex. The checker asks for load at least one on every
column, a weighted cost at each corner at most the benchmark `slope * s + intercept` there, and
`s1 ≤ (bins + 1) a0`, so that the columns exhaust the prefix. The weighted cost is bilinear and
the benchmark affine, so the bound holds on the whole rectangle. The checker verifies
each slab separately and checks that the slabs cover the cutoff interval.
-/

@[expose] public section

namespace Erdos361.Certificates.MovingCells

/-- The number of copies of `x` in a list, in kernel-friendly form. -/
def count (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq x y) (Nat.succ (count x l)) (count x l)

/-- A weighted row with signed integer coefficients and four corner costs. -/
structure Row where
  /-- The positive coefficients, encoded by repeated column indices. -/
  pos : List ℕ
  /-- The negative coefficients, encoded by repeated column indices. -/
  neg : List ℕ
  /-- The nonnegative dual multiplier. -/
  weight : NQ
  /-- The cost at `(s0, a0)`. -/
  cost00 : SQ
  /-- The cost at `(s0, a1)`. -/
  cost01 : SQ
  /-- The cost at `(s1, a0)`. -/
  cost10 : SQ
  /-- The cost at `(s1, a1)`. -/
  cost11 : SQ

/-- A closed rectangle of cutoffs and scales with a benchmark and a dual certificate. -/
structure Cell where
  /-- The least cutoff. -/
  s0 : NQ
  /-- The greatest cutoff. -/
  s1 : NQ
  /-- The least minimum scale. -/
  a0 : NQ
  /-- The greatest minimum scale. -/
  a1 : NQ
  /-- The slope of the benchmark `slope * s + intercept`. -/
  slope : SQ
  /-- The intercept of the benchmark. -/
  intercept : SQ
  /-- The number of window columns. -/
  bins : ℕ
  /-- The rows of positive weight. -/
  rows : List Row

/-- The load on column `i` from one sign of the row coefficients. -/
def loads (indices : Row → List ℕ) (c : Cell) (i : ℕ) : NQ :=
  c.rows.foldr (fun r acc => NQ.add (NQ.nsmul (count i (indices r)) r.weight) acc) (NQ.ofNat 0)

/-- The weighted cost at one corner. -/
def costs (corner : Row → SQ) (c : Cell) : SQ :=
  c.rows.foldr (fun r acc => SQ.add (SQ.mul (SQ.ofNQ r.weight) (corner r)) acc) (SQ.ofNat 0)

/-- The benchmark at the cutoff `s`. -/
def bench (c : Cell) (s : NQ) : SQ :=
  SQ.add (SQ.mul c.slope (SQ.ofNQ s)) c.intercept

/-- Every column has load at least one, each corner's weighted cost is at most the benchmark
there, and the columns reach the least scale. -/
def cellOK (c : Cell) : Bool :=
  (List.range c.bins).all (fun i =>
    NQ.le (NQ.add (NQ.ofNat 1) (loads Row.neg c i)) (loads Row.pos c i)) &&
  SQ.le (costs Row.cost00 c) (bench c c.s0) && SQ.le (costs Row.cost01 c) (bench c c.s0) &&
  SQ.le (costs Row.cost10 c) (bench c c.s1) && SQ.le (costs Row.cost11 c) (bench c c.s1) &&
  NQ.le c.s1 (NQ.nsmul (Nat.succ c.bins) c.a0)

/-- A sequence of cells covers the scales from `reach` to `finish` at every cutoff of
`[lo, hi]`, each cell starting by the reach of the earlier ones. -/
def scaleCover (lo hi finish : NQ) : List Cell → NQ → Bool
  | [], reach => NQ.le finish reach
  | c :: cs, reach => NQ.le c.s0 lo && NQ.le hi c.s1 &&
    NQ.le c.a0 reach && scaleCover lo hi finish cs (NQ.max reach c.a1)

/-- A cutoff interval with the cells that cover its scales. -/
structure Slab where
  /-- The left cutoff endpoint. -/
  lo : NQ
  /-- The right cutoff endpoint. -/
  hi : NQ
  /-- Cells covering the scale interval. -/
  cells : List Cell

/-- The cells of a slab are checked and cover the scales `[start, stop]` at its cutoffs. -/
def slabOK (start stop : NQ) (slab : Slab) : Bool :=
  slab.cells.all cellOK && scaleCover slab.lo slab.hi stop slab.cells start

/-- Consecutive cutoff intervals `[lo, hi]` cover the cutoffs from `reach` to `finish`. -/
def cutoffCover (finish : NQ) : List (NQ × NQ) → NQ → Bool
  | [], reach => NQ.le finish reach
  | i :: is, reach => NQ.le i.1 reach && cutoffCover finish is (NQ.max reach i.2)

end Erdos361.Certificates.MovingCells
