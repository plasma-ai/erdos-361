module

public import Erdos361.Certificates.Cert6C.Rows

/-! # Exact checker for the finite prime-order receiver exclusions -/

@[expose] public section

namespace Erdos361.Certificates.Cert6C

/-- The fixed prefix cutoff. -/
def cutoff : NQ := ⟨11, 25⟩

/-- The fixed bound on the normalized prefix. -/
def bound : NQ := ⟨37, 363⟩

/-- The zero-label bound for the order-eleven refinement. -/
def denseZeroBound : NQ := ⟨9, 25⟩

/-- The zero-label cap at `11/26` is ordinary packing outside order eleven. -/
def originalZeroBound (e : ℕ) (lo : NQ) : NQ :=
  if e = 11 then denseZeroBound else NQ.tsub cutoff lo

/-- A named inequality and its nonnegative multiplier. -/
abbrev WeightedRow := Row × NQ

/-- The named row's nonnegative upper bound, with natural subtraction truncated at zero. -/
def rhsAt (s lo C zeroBound : NQ) (r : Row) : NQ :=
  let one := NQ.ofNat 1
  match r with
  | .cap _ => NQ.tsub s lo
  | .tail w => NQ.tsub (NQ.add (NQ.nsmul w.length s) C) one
  | .deficit w => NQ.add (NQ.add s (NQ.tsub (NQ.nsmul w.length s) one)) (NQ.tsub C s)
  | .receiver w =>
    let extra := NQ.tsub one (NQ.add (NQ.nsmul (w.length - 1) s) lo)
    NQ.tsub (NQ.add (NQ.add (NQ.nsmul w.length s) (NQ.tsub C s)) extra) one
  | .denseZero => zeroBound

/-- The named row's upper bound at the cutoff `11/26`. -/
abbrev rhs (lo C : NQ) (r : Row) : NQ := rhsAt cutoff lo C denseZeroBound r

/-- Confirm that a word has the required arity and uses only positive labels. -/
def wordOK (Q : List ℕ) (minimum : ℕ) (w : List ℕ) : Bool :=
  Nat.ble minimum w.length && Nat.ble w.length 8 && w.all (fun r => decide (r ∈ Q))

/-- Confirm the assumptions of one named row. -/
def rowOKAt (allowDense : Bool) (e : ℕ) (T Q : List ℕ) : Row → Bool
  | .cap r => decide (r ∈ 0 :: Q)
  | .tail w => wordOK Q 1 w && decide (complement e w ∈ T)
  | .deficit w => wordOK Q 1 w && Nat.beq (w.sum % e) (e - 1)
  | .receiver [] => false
  | .receiver (r :: w) =>
    wordOK Q 2 (r :: w) && Nat.beq ((r :: w).sum % e) (e - 1) && decide (r ∈ T)
  | .denseZero => allowDense || (Nat.beq e 11 && decide (T = [0, 1, 2, 3, 4]) && decide (Q = [1, 2, 3, 4]))

/-- The checks at `11/26` use the dense-zero row only in the selected order-eleven branch. -/
abbrev rowOK (e : ℕ) (T Q : List ℕ) (r : Row) : Bool := rowOKAt false e T Q r

/-- Add row contributions using kernel rational arithmetic. -/
def sum (f : WeightedRow → NQ) : List WeightedRow → NQ
  | [] => NQ.ofNat 0
  | r :: rows => NQ.add (f r) (sum f rows)

/-- An empty certificate uses the packing bound. Otherwise check row validity, dual load and cost. -/
def branchOKAt (e : ℕ) (T Q : List ℕ) (s lo C zeroBound bound : NQ) (rows : List WeightedRow)
    (allowDense : Bool := false) : Bool :=
  let budget := NQ.nsmul e bound
  if rows.isEmpty then
    NQ.le (NQ.nsmul (Q.length + 1) (NQ.tsub s lo)) budget
  else
    rows.all (fun (r, _) => rowOKAt allowDense e T Q r) &&
    (0 :: Q).all (fun r => NQ.le (NQ.ofNat 1) (sum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows)) &&
    NQ.le (sum (fun (r, w) => NQ.mul w (rhsAt s lo C zeroBound r)) rows) budget

/-- The branch check at cutoff `11/26` and benchmark `37/364`. -/
abbrev branchOK (e : ℕ) (T Q : List ℕ) (lo C : NQ) (rows : List WeightedRow) : Bool :=
  branchOKAt e T Q cutoff lo C (originalZeroBound e lo) bound rows

end Erdos361.Certificates.Cert6C
