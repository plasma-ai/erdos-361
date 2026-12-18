module

public import Erdos361.Certificates.Cert6C.Checker
public import Erdos361.Certificates.Cert6C.Coverage
public import Erdos361.Certificates.Row6PairCap.Rows

/-! # Exact checkers for the row 6 receiver and order-nine duals

The receiver checker is that of `Cert6C` at the cutoff `37/84` and bound `3/28`, without the
order-eleven dense-zero row. The order-nine checker bounds the shifted masses by
`9 · 3/28 - (37/84 - 1/3) = 6/7`. -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Row WeightedRow wordOK sum)

/-- The row 6 cutoff. -/
def cutoff : NQ := ⟨37, 83⟩

/-- The row 6 bound. -/
def bound : NQ := ⟨3, 27⟩

/-- A named receiver row is valid as in `Cert6C`; the dense-zero row is not used. -/
def receiverRowOK (e : ℕ) (T Q : List ℕ) : Row → Bool
  | .denseZero => false
  | row => Cert6C.rowOK e T Q row

/-- The named receiver row's nonnegative upper bound, with subtraction truncated at zero. -/
def receiverRhs (lo C : NQ) (r : Row) : NQ :=
  let one := NQ.ofNat 1
  match r with
  | .cap _ => NQ.tsub cutoff lo
  | .tail w => NQ.tsub (NQ.add (NQ.nsmul w.length cutoff) C) one
  | .deficit w => NQ.add (NQ.add cutoff (NQ.tsub (NQ.nsmul w.length cutoff) one)) (NQ.tsub C cutoff)
  | .receiver w =>
    let extra := NQ.tsub one (NQ.add (NQ.nsmul (w.length - 1) cutoff) lo)
    NQ.tsub (NQ.add (NQ.add (NQ.nsmul w.length cutoff) (NQ.tsub C cutoff)) extra) one
  | .denseZero => NQ.ofNat 0

/-- An empty certificate uses the packing bound. Otherwise check row validity, dual load and
cost. -/
def receiverOK (e : ℕ) (T Q : List ℕ) (lo C : NQ) (rows : List WeightedRow) : Bool :=
  let budget := NQ.nsmul e bound
  if rows.isEmpty then
    NQ.le (NQ.nsmul (Q.length + 1) (NQ.tsub cutoff lo)) budget
  else
    rows.all (fun (r, _) => receiverRowOK e T Q r) &&
    (0 :: Q).all (fun r => NQ.le (NQ.ofNat 1) (sum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows)) &&
    NQ.le (sum (fun (r, w) => NQ.mul w (receiverRhs lo C r)) rows) budget

/-- A cap, tail or deficit row at order nine. -/
inductive NineRow where
  | cap (label : ℕ)
  | tail (word : List ℕ)
  | deficit (word : List ℕ)

/-- The mass slots counted by an order-nine row, with repetitions retained. -/
def NineRow.slots : NineRow → List ℕ
  | .cap r => [r]
  | .tail w => w
  | .deficit w => 0 :: w

/-- A named order-nine row and its nonnegative multiplier. -/
abbrev WeightedNineRow := NineRow × NQ

/-- A half support, a positive support and their weighted order-nine rows. -/
abbrev NineBranch := List ℕ × List ℕ × List WeightedNineRow

/-- Confirm the assumptions of one named order-nine row. -/
def nineRowOK (T Q : List ℕ) : NineRow → Bool
  | .cap r => decide (r ∈ 0 :: Q)
  | .tail w => wordOK Q 1 w && decide (nineComplement w ∈ T)
  | .deficit w => wordOK Q 1 w && Nat.beq (nineComplement w) 0

/-- The named order-nine row's nonnegative upper bound. -/
def nineRhs : NineRow → NQ
  | .cap r => cond (Nat.beq r 0) ⟨1, 2⟩ cutoff
  | .tail w =>
    NQ.tsub (NQ.add (NQ.nsmul w.length cutoff) (cond (Nat.beq (nineComplement w) 0) ⟨1, 2⟩ ⟨1, 1⟩))
      (NQ.ofNat 1)
  | .deficit w => NQ.add ⟨1, 2⟩ (NQ.tsub (NQ.nsmul w.length cutoff) (NQ.ofNat 1))

/-- Add order-nine row contributions using kernel rational arithmetic. -/
def nineSum (f : WeightedNineRow → NQ) : List WeightedNineRow → NQ
  | [] => NQ.ofNat 0
  | r :: rows => NQ.add (f r) (nineSum f rows)

/-- Check row validity, dual load at least one on the zero label and on `Q`, and cost at most
`6/7`. -/
def nineOK (T Q : List ℕ) (rows : List WeightedNineRow) : Bool :=
  rows.all (fun (r, _) => nineRowOK T Q r) &&
  (0 :: Q).all (fun r => NQ.le (NQ.ofNat 1) (nineSum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows)) &&
  NQ.le (nineSum (fun (r, w) => NQ.mul w (nineRhs r)) rows) ⟨6, 6⟩

end Erdos361.Certificates.Row6PairCap
