module

public import Erdos361.Certificates.Dense.Checker

/-! # Exact dual certificates for the fixed and moving cells of Row 20 -/

@[expose] public section

namespace Erdos361.Row20.Joint

open Erdos361.Certificates

/-- A weighted row with signed integer coefficients and two endpoint costs. -/
structure Row where
  /-- The row index used to identify donor rows. -/
  index : ℕ

  /-- The positive coefficients, encoded by repeated column indices. -/
  pos : List ℕ
  /-- The negative coefficients, encoded by repeated column indices. -/
  neg : List ℕ
  /-- The nonnegative dual multiplier. -/
  weight : NQ
  /-- The cost at the left endpoint of the minimum-scale interval. -/
  costLo : NQ
  /-- The cost at the right endpoint of the minimum-scale interval. -/
  costHi : NQ

/-- A closed cutoff and scale rectangle with a fixed or moving dual certificate. -/
structure Cell where
  /-- Whether to apply the rows at the fixed cutoff `921/3080`. -/
  fixed : Bool
  /-- The least eligible cutoff for the row proof. -/
  sLo : NQ
  /-- The greatest eligible cutoff for the row proof. -/
  sHi : NQ
  /-- The least eligible minimum scale. -/
  aLo : NQ
  /-- The greatest eligible minimum scale. -/
  aHi : NQ
  /-- The number of window columns. -/
  bins : ℕ
  /-- The rows of positive load in the certificate. -/
  rows : List Row

/-- The sum of per-row rational quantities, using kernel-form arithmetic. -/
def sum (f : Row → NQ) : List Row → NQ
  | [] => NQ.ofNat 0
  | r :: rs => NQ.add (f r) (sum f rs)

/-- Dual load contributed by the positive or negative coefficients of the rows. -/
def loads (indices : Row → List ℕ) (c : Cell) (i : ℕ) : NQ :=
  sum (fun r => NQ.nsmul (Dense.Kernel.count i (indices r)) r.weight) c.rows

/-- The weighted cost at either endpoint of the minimum-scale interval. -/
def costs (endpoint : Row → NQ) (c : Cell) : NQ :=
  sum (fun r => NQ.mul r.weight (endpoint r)) c.rows

/-- The cutoff used to construct the rows at the top of their rectangle. -/
def sampling (c : Cell) : NQ := cond c.fixed (NQ.ofFrac 921 3080) c.sHi

/-- The fixed anchor budget or the ramp evaluated at the lowest moving cutoff. -/
def budget (c : Cell) : NQ := cond c.fixed (NQ.ofFrac 3 56)
  (NQ.divNat (NQ.tsub (NQ.nsmul 3 c.sLo) (NQ.ofFrac 3 10)) 11)

/-- Every window is covered with load at least one, both endpoint costs fit the budget,
and the last counted window reaches past the minimum scale. -/
def cellOK (c : Cell) : Bool :=
  (List.range c.bins).all (fun i =>
    NQ.le (NQ.add (NQ.ofNat 1) (loads Row.neg c i)) (loads Row.pos c i)) &&
  NQ.le (costs Row.costLo c) (budget c) && NQ.le (costs Row.costHi c) (budget c) &&
  NQ.le (sampling c) (NQ.nsmul (Nat.succ c.bins) c.aLo)

/-- A cutoff interval with selected indices into the list of checked cells. -/
structure Slab where
  /-- The left cutoff endpoint. -/
  lo : NQ
  /-- The right cutoff endpoint. -/
  hi : NQ
  /-- A sequence of cells covering the minimum-scale interval. -/
  cells : List ℕ

/-- The cells of a slab, keeping valid indices into the checked cell list. -/
def Slab.select (slab : Slab) (cells : List Cell) : List Cell :=
  slab.cells.filterMap (fun i => cells[i]?)

/-- Check that a sequence of cells reaches the end scale, with overlapping scale intervals
and a cutoff interval covering the entire slab at each step. -/
def scaleCover (lo hi endScale : NQ) : List Cell → NQ → Bool
  | [], reach => NQ.le endScale reach
  | c :: cs, reach => NQ.le c.sLo lo && NQ.le hi c.sHi &&
    NQ.le c.aLo reach && scaleCover lo hi endScale cs (NQ.max reach c.aHi)

/-- The selected cells cover the middle scales on the slab. -/
def slabOK (cells : List Cell) (slab : Slab) : Bool :=
  scaleCover slab.lo slab.hi (NQ.ofFrac 1223 29260) (slab.select cells) (NQ.ofFrac 27 1000)

/-- Check that consecutive slabs cover the whole cutoff range. -/
def cutoffCover : List Slab → NQ → Bool
  | [], reach => NQ.le (NQ.ofFrac 3 10) reach
  | slab :: ss, reach => NQ.le slab.lo reach && cutoffCover ss (NQ.max reach slab.hi)

end Erdos361.Row20.Joint
