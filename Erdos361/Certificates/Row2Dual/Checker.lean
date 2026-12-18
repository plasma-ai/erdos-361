module

public import Erdos361.Certificates.Row20Joint.Checker

/-! # Fixed dual certificates for the middle scales of Row 2 -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Erdos361.Certificates Erdos361.Row20.Joint

/-- Check the dual with the fixed sampling cutoff and the fixed budget. -/
def fixedCellOK (c : Cell) : Bool := c.fixed && cellOK c

/-- Recognize the packing and nesting rows using a sampling cutoff and endpoint costs. -/
def elementaryRowOKAt (s : NQ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | [i], [] =>
      NQ.le (NQ.tsub s (NQ.nsmul (i + 1) c.aLo)) r.costLo &&
      NQ.le (NQ.tsub s (NQ.nsmul (i + 1) c.aHi)) r.costHi
  | [j], [i] => decide (i ≤ j)
  | _, _ => false

/-- The packing and nesting checks at the fixed Row 2 cutoff. -/
def elementaryRowOK (c : Cell) (r : Row) : Bool := elementaryRowOKAt (NQ.ofFrac 921 3080) c r

/-- Recognize a paired row whose samples obey the word budget throughout the cell. -/
def untrimmedRowOK (h : ℕ) (rate : NQ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | [i, j], [] =>
      NQ.le (NQ.ofFrac (2 * h * 921) 3080)
        (NQ.add (NQ.ofNat 1) (NQ.nsmul (h * (i + j) + 1) c.aLo)) &&
      NQ.le (NQ.mul rate c.aLo) r.costLo && NQ.le (NQ.mul rate c.aHi) r.costHi
  | _, _ => false

/-- A pair cost at one endpoint, allowing the centered trim when the word budget is exceeded. -/
def pairCost (h i j : ℕ) (rate s a : NQ) : NQ :=
  let gap := NQ.tsub (NQ.nsmul (2 * h) s) (NQ.add (NQ.ofNat 1) (NQ.nsmul (h * (i + j) + 1) a))
  NQ.add (NQ.mul rate a) (NQ.divNat gap (h * if i = j then 1 else 2))

/-- Recognize either a budgeted pair or one with its checked strip charge. -/
def pairRowOK (h : ℕ) (rate : NQ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | [i, j], [] => decide (i ≤ j) && NQ.le (pairCost h i j rate (sampling c) c.aLo) r.costLo &&
      NQ.le (pairCost h i j rate (sampling c) c.aHi) r.costHi
  | _, _ => false

end Erdos361.Row2.Dual
