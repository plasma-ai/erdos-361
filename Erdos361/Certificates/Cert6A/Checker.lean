module

public import Erdos361.Certificates.Cert6A.Rows

/-! # Exact checker for the prime ramp duals -/

@[expose] public section

namespace Erdos361.Certificates.Cert6A

/-- A rank row and its nonnegative dual multiplier. -/
abbrev WeightedRow := Row × NQ

/-- Sum a rational quantity over a list in kernel arithmetic. -/
def sum (f : WeightedRow → NQ) : List WeightedRow → NQ
  | [] => NQ.ofNat 0
  | row :: rows => NQ.add (f row) (sum f rows)

/-- Check the rank-word threshold or the monotonicity comparison. -/
def rowOK (p J : ℕ) : Row → Bool
  | .word rs => !rs.isEmpty && rs.all (fun j => Nat.blt j J) &&
      Nat.ble (p - 1) (rs.foldr (fun j n => Nat.add (Nat.succ j) n) 0)
  | .order i j => Nat.ble i j && Nat.blt j J

/-- The triangular prime-rank bound. -/
def rankBound (p J : ℕ) : NQ :=
  NQ.ofFrac (Nat.mul J (Nat.succ J)) (Nat.mul 2 (p - 1))

/-- Check that the combined lower rows lie below the all-ones objective and have
constant at least the triangular bound. -/
def dualOK (p J : ℕ) (rows : List WeightedRow) : Bool :=
  rows.all (fun r => rowOK p J r.1) &&
  (List.range J).all (fun j =>
    NQ.le (sum (fun (r, w) => NQ.nsmul (r.pos.count j) w) rows)
      (NQ.add (NQ.ofNat 1) (sum (fun (r, w) => NQ.nsmul (r.neg.count j) w) rows))) &&
  NQ.le (rankBound p J) (sum (fun (r, w) => NQ.nsmul r.rhs w) rows)

/-- Check the affine prime-conductor envelope at a vacancy endpoint. -/
def endpointOK (p J : ℕ) (s w B : NQ) : Bool :=
  let L := rankBound p J
  NQ.le (NQ.add (NQ.nsmul (Nat.succ J) s) (NQ.mul L w))
    (NQ.add (NQ.add (NQ.nsmul p B) L) w)

end Erdos361.Certificates.Cert6A
