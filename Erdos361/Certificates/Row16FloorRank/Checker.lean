module

public import Erdos361.Certificates.Row16G15Shifted.Checker

/-! # Frozen rank integral cells for the floor-rounded pairs -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRank

open Row16G15Shifted (Cell)

/-- Equally spaced cutoff knots between `8/27` and `256/825`. -/
def sKnot (i : ℕ) : NQ := (NQ.ofFrac 8 27).add (NQ.nsmul i (NQ.ofFrac 13 7425))

/-- Equally spaced least-period knots between zero and `17/200`. -/
def aKnot (j : ℕ) : NQ := NQ.nsmul j (NQ.ofFrac 17 2400)

/-- The upper bound on the floor remainder loss on this rectangle. -/
def loss (i j : ℕ) : NQ :=
  ((NQ.ofFrac 1 2).mul (aKnot (j + 1))).min
    (((NQ.nsmul 4 (sKnot (i + 1))).tsub (NQ.ofNat 1)).tsub ((NQ.ofFrac 5 2).mul (aKnot j)))

/-- Reuse the integral cell with a frozen budget of twice the lower cutoff
minus the loss. Its last field encodes the loss in units of four fifths. -/
def cell (i j : ℕ) : Cell := ⟨sKnot i, sKnot (i + 1), aKnot j, (NQ.ofFrac 5 4).mul (loss i j)⟩

/-- The finite odd quotient orders not dividing sixty. -/
def orders : List ℕ := [11, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41]

/-- Every scalar gate and score in a cutoff block is checked with exact arithmetic. -/
def blockOK (i : ℕ) : Bool := (List.range 12).all fun j =>
  (cell i j).gate && orders.all (fun e => (cell i j).scoreOK e)

end Erdos361.Certificates.Row16FloorRank
