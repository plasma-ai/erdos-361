module

public import Erdos361.Certificates.Row16R40Envelope.Checker

/-! # A frozen rank integral for the shifted half-pair ceiling -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Shifted

open Row16R40Envelope (occupancy point word)

/-- Bounds on the cutoff and the true minimum on one rectangle. -/
structure Cell where
  lower : NQ
  upper : NQ
  small : NQ
  large : NQ

/-- The weakest complementary tail budget on this cell. -/
def Cell.budget (C : Cell) : NQ :=
  (NQ.nsmul 2 C.lower).tsub ((NQ.ofFrac 4 5).mul C.large)

/-- The weakest early cutoff enforced by the doubled tail. -/
def Cell.early (C : Cell) : NQ := (NQ.nsmul 2 C.budget).tsub (NQ.ofNat 1)

/-- A cut through the available widths measured from the lower bound on the minimum. -/
def Cell.cut (C : Cell) (m i : ℕ) : NQ :=
  (point C.upper C.budget m i).tsub C.small

/-- The shifted early cutoff, measured from the lower bound on the minimum. -/
def Cell.split (C : Cell) : NQ := C.early.tsub C.small

/-- A single rank rectangle integrated below and above the shifted early cutoff. -/
def Cell.term (C : Cell) (e m i : ℕ) : NQ :=
  let K := occupancy e 60 m (word m i)
  let x := C.cut m i
  let y := C.cut m (i + 1)
  (NQ.nsmul (min K 2) ((y.min C.split).tsub (x.min C.split))).add
    (NQ.nsmul K ((y.tsub C.split).tsub (x.tsub C.split)))

/-- The upper total width across all occupied labels at a fixed order. -/
def Cell.score (C : Cell) (e : ℕ) : NQ :=
  let m := (e + 1) / 2
  (List.range m).foldr (fun i z => (C.term e m i).add z) (NQ.ofNat 0)

/-- The scalar inequalities needed to use the frozen cuts. -/
def Cell.gate (C : Cell) : Bool :=
  C.small.le C.upper && ((NQ.ofFrac 4 5).mul C.large).le (NQ.nsmul 2 C.lower) &&
  (NQ.ofNat 1).le (NQ.nsmul 2 C.budget) && C.small.le C.early &&
  C.early.le C.upper && C.upper.le C.budget &&
  (NQ.ofFrac 1 6).le (NQ.nsmul 2 C.lower)

/-- The checked width is below the benchmark at the cell's lower cutoff. -/
def Cell.scoreOK (C : Cell) (e : ℕ) : Bool :=
  (C.score e).lt ((NQ.ofFrac e 7).mul ((NQ.nsmul 2 C.lower).tsub (NQ.ofFrac 1 6)))

/-- The finite orders where an occupancy-only comparison suffices. -/
def orders : List ℕ := [11, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41]

end Erdos361.Certificates.Row16G15Shifted
