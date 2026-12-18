module

public import Erdos361.Certificates.Row2Dual.Checker

/-! # Sparse-suffix rows of the fixed middle dual -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Erdos361.Certificates Erdos361.Row20.Joint

/-- The largest possible suffix cutoff in the cell at a sampled top, clipped below at `1/30`. -/
def sparseCutoffAt (s : NQ) (c : Cell) (i : ℕ) : NQ :=
  NQ.max (NQ.ofFrac 1 30) (NQ.tsub s (NQ.nsmul i c.aLo))

/-- The largest suffix cutoff at the fixed Row 2 anchor. -/
def sparseCutoff (c : Cell) (i : ℕ) : NQ := sparseCutoffAt (NQ.ofFrac 921 3080) c i

/-- The sparse envelope evaluated on kernel-form rationals. -/
def sparseCost (t : NQ) : NQ :=
  let square := NQ.mul t t
  NQ.div square (NQ.tsub (NQ.add (NQ.ofNat 1) t) (NQ.divNat square 4))

/-- Recognize a suffix and check its common upper bound at the sampled cutoff. -/
def sparseRowOKAt (s : NQ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | i :: is, [] => decide (i < c.bins) && (i :: is == List.range' i (c.bins - i)) &&
      NQ.le (sparseCost (sparseCutoffAt s c i)) r.costLo &&
      NQ.le (sparseCost (sparseCutoffAt s c i)) r.costHi
  | _, _ => false

/-- The sparse-suffix test at the fixed Row 2 cutoff. -/
def sparseRowOK (c : Cell) (r : Row) : Bool := sparseRowOKAt (NQ.ofFrac 921 3080) c r

end Erdos361.Row2.Dual
