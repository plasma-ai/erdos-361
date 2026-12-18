module

public import Erdos361.Certificates.Row16R40Cells.Recorded

/-! # Exact reciprocal-knot and donor checks for the tiny R40 scales -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)
open Row16R40Rates (rate)
open Row16R40Envelope (prefixRecords)

/-- The largest minimum treated by the tiny-period proof. -/
def tinyScale : NQ := NQ.ofFrac 1 1000

/-- The small shift at which an additional pure-word arity becomes available. -/
def tinyKnotQ (h : ℕ) : NQ := (NQ.ofFrac 1 4).tsub (NQ.ofFrac 1 h)

/-- The drop in the checked pure-word rate at a reciprocal knot. -/
def tinyDeltaQ (h : ℕ) : NQ := (rate (Nat.sub h 1)).tsub (rate h)

/-- The knot arities. -/
def tinyIndices : List ℕ := List.range' 5 11

/-- Accumulate nonnegative rational terms on the knot grid. -/
def sumQ : List NQ → NQ
  | [] => NQ.ofNat 0
  | q :: qs => q.add (sumQ qs)

/-- The integrated contribution of all rate drops through the specified distance. -/
def tinyDropQ (w : NQ) : NQ :=
  sumQ (tinyIndices.map fun h => (tinyDeltaQ h).mul (w.tsub (tinyKnotQ h)))

/-- The discontinuous rectangle correction in units of one small period. -/
def tinyGainQ (w : NQ) : NQ :=
  sumQ (tinyIndices.map fun h => cond ((tinyKnotQ h).le w) (tinyDeltaQ h) (NQ.ofNat 0))

/-- The exact tiny-period loss at a rational endpoint. -/
def tinyLossQ (U w : NQ) : NQ :=
  let zeroTerm := (rate 4).mul w
  cond (U.le (NQ.ofFrac 6 23)) zeroTerm
    ((zeroTerm.tsub (tinyDropQ w)).add (tinyScale.mul (tinyGainQ w)))

/-- A closed piece between consecutive reciprocal knots. -/
structure TinyPiece where
  /-- Left shift. -/
  lo : NQ
  /-- Right shift. -/
  hi : NQ

/-- One tiny-period certificate for a cutoff block. -/
structure TinyCell where
  /-- Positive retained prefix. -/
  p : NQ
  /-- Upper bound on the retained prefix mass. -/
  prefixCost : NQ
  /-- Left shift. -/
  w₀ : NQ
  /-- Right shift. -/
  w₁ : NQ
  /-- Ordered pieces with no interior reciprocal knot. -/
  pieces : List TinyPiece
  /-- A common packing or translated donor choice on the strip. -/
  donor : List (ℕ × ℕ)

/-- The chord of the loss on one piece. -/
def tinyChordForm (U : NQ) (w : TinyPiece) : Affine :=
  (Affine.constant (tinyLossQ U w.lo)).add ((Affine.arg.sub (Affine.constant w.lo)).mul
    ((tinyLossQ U w.hi).tsub (tinyLossQ U w.lo) |>.div (w.hi.tsub w.lo)))

/-- The remaining donor budget with the chord as a conservative loss. -/
def tinyMassForm (L U : NQ) (c : TinyCell) (w : TinyPiece) : Affine :=
  (((Affine.constant (rampQ L)).sub (Affine.constant c.prefixCost)).sub
    (Affine.constant ((rate 3).mul ((U.tsub (NQ.ofFrac 1 4)).add tinyScale)))).sub (tinyChordForm U w)

/-- The right endpoint of the tiny donor. -/
def tinyRightForm : Affine := (Affine.constant (NQ.ofFrac 1 4)).sub Affine.arg

/-- The right landing or width test at the largest possible tiny period. -/
def tinyAfterOK (v b z : Affine) (lo hi : NQ) (d k h mode : ℕ) : Bool :=
  let α := (Affine.constant tinyScale).nsmul d
  match mode with
  | 0 => afterOK v b z lo hi d k h 0
  | 1 => Nat.ble (Nat.mul 4 k) h &&
      ((z.nsmul (Nat.mul (Nat.mul k (Nat.add (Nat.sub h (Nat.mul 2 k)) 2)) d)).sub α).checkLT lo hi
  | 2 => Nat.blt h (Nat.mul 4 k) &&
      ((z.nsmul (Nat.mul (Nat.mul (Nat.sub h (Nat.mul 2 k)) (Nat.succ k)) d)).sub α).checkLT lo hi
  | 3 => Nat.blt h (Nat.mul 4 k) &&
      (((z.nsmul (Nat.mul (Nat.mul (Nat.mul 2 k) (Nat.succ k)) d)).sub
        ((b.sub v).nsmul (Nat.sub (Nat.mul 4 k) h))).sub α).checkLT lo hi
  | _ => false

/-- Check the tiny translated Lev witness in the single shift variable. -/
def tinyTypeOK (v b z : Affine) (lo hi : NQ) (dk witness : ℕ × ℕ) : Bool :=
  let d := dk.1
  let k := dk.2
  let h := witness.1
  let mode := witness.2
  if Nat.beq h 0 then typeOK false v b z lo hi dk witness
  else Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 &&
    (leftGate false v b z d k h).checkLT lo hi && tinyAfterOK v b z lo hi d k h mode

/-- Check the full donor and geometry on one closed shift piece. -/
def tinyPieceOK (L U : NQ) (c : TinyCell) (w : TinyPiece) : Bool :=
  let v := Affine.constant c.p
  let b := tinyRightForm
  let z := tinyMassForm L U c w
  w.lo.lt w.hi &&
    (tinyLossQ U w.lo).le (tinyLossQ U w.hi) &&
    (tinyDropQ w.lo).le ((rate 4).mul w.lo) && (tinyDropQ w.hi).le ((rate 4).mul w.hi) &&
    tinyIndices.all (fun h => !(w.lo.lt (tinyKnotQ h) && (tinyKnotQ h).lt w.hi)) &&
    z.checkLT w.lo w.hi && ((z.nsmul 6).sub (b.sub v)).checkLT w.lo w.hi &&
    (types.zip c.donor).all (fun dw => tinyTypeOK v b z w.lo w.hi dw.1 dw.2)

/-- The shift pieces form a closed chain. -/
def tinyChain (start finish : NQ) : List TinyPiece → Bool
  | [] => equalQ start finish
  | w :: ws => equalQ start w.lo && tinyChain w.hi finish ws

/-- The positive tiny prefix appears in the shared admitted-prefix table. -/
def tinyPrefixRecordedQ (U : NQ) (c : TinyCell) : Bool :=
  prefixRecords.any fun p => literalEq p.1 U && literalEq p.2.1 c.p && literalEq p.2.2 c.prefixCost

/-- Check the tiny strip, its shift cover, and its donor choices. -/
def tinyOK (L U : NQ) (c : TinyCell) : Bool :=
  let j := (c.w₁.div tinyScale).floorNat
  tinyScale.lt c.p && (NQ.ofNat 0).lt c.w₀ && c.w₀.lt c.w₁ && c.w₁.lt (NQ.ofFrac 1 4) &&
    Nat.blt 0 j && tinyPrefixRecordedQ U c &&
    (c.p.add c.w₁).le (NQ.ofFrac 1 4) && (c.w₀.nsmul (Nat.succ j)).le (c.w₁.nsmul j) &&
    Nat.beq c.donor.length types.length && tinyChain c.w₀ c.w₁ c.pieces && c.pieces.all (tinyPieceOK L U c)

end Erdos361.Certificates.Row16R40Cells
