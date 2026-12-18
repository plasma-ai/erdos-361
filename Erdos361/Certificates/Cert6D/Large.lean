module

public import Erdos361.Certificates.Kernel

/-! # Rectangle checker for the large-order rank envelope -/

@[expose] public section

namespace Erdos361.Certificates.Cert6D

/-- The right endpoint and left-endpoint arity of an integral rectangle. An arity of zero
uses the minimum-scale floor. -/
structure Band where
  right : NQ
  arity : ℕ

/-- The rank envelope cutoff `11/26`. -/
def rankCutoff : NQ := ⟨11, 25⟩

/-- The largest possible normalized unpaired rank. -/
def rankEnd : NQ := ⟨5, 17⟩

/-- Check the proper-divisor breakpoints and the full-order analytic tail. -/
def breakpointOK (k : ℕ) (left : NQ) : Bool :=
  Nat.ble 2 k && Nat.ble k 40 &&
  NQ.le (NQ.add (NQ.ofFrac 1 (Nat.mul 2 k)) (NQ.ofFrac 1 201)) left &&
  (List.range' 2 398).all (fun d =>
    Nat.beq (Nat.mod d 2) 0 || Nat.beq (Nat.mod 105 d) 0 ||
      NQ.le (NQ.ofFrac (Nat.div (Nat.sub (Nat.add (Nat.div (Nat.sub d 1) 2) k) 1) k) d) left)

/-- The height of a rectangle bounding the width integrand. -/
def bandWidthAt (cutoff lo C : NQ) (k : ℕ) : NQ :=
  NQ.tsub cutoff (NQ.max lo (NQ.divNat (NQ.tsub (NQ.ofNat 1) C) k))

/-- The integral envelope evaluated with the supplied upper bound on its integral. -/
def bandScoreAt (cutoff lo C z area : NQ) : NQ :=
  NQ.add (NQ.add (NQ.divNat (NQ.tsub cutoff lo) 201) area)
    (NQ.mul (NQ.tsub (NQ.ofFrac 5 9) (NQ.nsmul 2 z))
      (NQ.tsub cutoff (NQ.divNat (NQ.tsub (NQ.ofNat 1) C) 2)))

/-- Check both ends of each rectangle and continuity of the domain through the last knot. -/
def bandsOKAt (cutoff target lo C : NQ) : NQ → NQ → List Band → Bool
  | left, area, [] => NQ.le rankEnd left && NQ.le left rankEnd &&
      NQ.le (bandScoreAt cutoff lo C left area) target
  | left, area, band :: bands =>
    let next := NQ.add area (NQ.mul (NQ.tsub band.right left) (bandWidthAt cutoff lo C band.arity))
    NQ.le left band.right && NQ.le band.right rankEnd &&
      (Nat.beq band.arity 0 || breakpointOK band.arity left) &&
      NQ.le (bandScoreAt cutoff lo C left area) target &&
      NQ.le (bandScoreAt cutoff lo C band.right next) target &&
      bandsOKAt cutoff target lo C band.right next bands

/-- The large-order check at cutoff `11/26` and target `37/364`. -/
def bandsOK (lo C : NQ) (left area : NQ) (bands : List Band) : Bool :=
  bandsOKAt rankCutoff ⟨37, 363⟩ lo C left area bands

end Erdos361.Certificates.Cert6D
