module

public import Erdos361.Certificates.T1Windows.Rows

/-! # Endpoint and chain checks for reverse windows -/

@[expose] public section

namespace Erdos361.Certificates.T1Windows

/-- The numeric contribution of one term at an endpoint. -/
def termValue (a s : NQ) (t : Term) : NQ :=
  (t.rate.mul a).add (t.cut.elim (NQ.ofNat 0) fun j => s.tsub (a.nsmul j))

/-- Sum without introducing a rational normalization procedure. -/
def nqSum : List NQ → NQ
  | [] => NQ.ofNat 0
  | t :: ts => t.add (nqSum ts)

/-- Verify all conductor gates for one chosen pair cap at an endpoint. -/
def pairOK (strip : Strip) (a s : NQ) (st : ℕ × ℕ) : Bool :=
  let (d,j) := st
  Nat.beq d 0 || (Nat.ble 5 d && Nat.beq (d % 2) 1 && Nat.ble d (5 + 2 * strip.ceilings.length) &&
    strip.ceilings.zipIdx.all (fun (C,i) =>
      let e := 5 + 2 * i
      Nat.ble d e || (s.nsmul (gateLeft e d)).le
        ((a.nsmul (gateRight j e d)).add (C.nsmul (2 * d)))))

/-- Check trimming, omission, every cap and the mass bound at a single endpoint. -/
def endpointOK (strip : Strip) (p : Plan) (a s : NQ) : Bool :=
  s.le strip.right &&
  (s.nsmul 4).le ((NQ.ofNat 1).add (a.nsmul (2 * p.k - 1))) &&
  ((p.pairs.zipIdx ((p.k + 1) / 2)).all (pairOK strip a s)) &&
  ((((strip.right.add (nqSum (p.terms.map (termValue a s)))).nsmul 5).add (NQ.ofFrac 1 4)).le
    ((s.nsmul 5).add (strip.left.nsmul 2)))

/-- Check the number of pair terms and the two endpoints. -/
def pieceOK (strip : Strip) (b : Piece) : Bool :=
  Nat.ble 1 b.plan.k && Nat.beq b.plan.pairs.length (b.plan.k / 2) &&
    b.lo.lt b.hi && endpointOK strip b.plan b.lo b.trimLo && endpointOK strip b.plan b.hi b.trimHi

/-- All pieces are certified, begin by the current endpoint, and reach the required upper scale. -/
def chainOK (strip : Strip) (finish : NQ) : NQ → List Piece → Bool
  | start, [] => finish.le start
  | start, b :: bs => b.lo.le start && pieceOK strip b && chainOK strip finish b.hi bs

end Erdos361.Certificates.T1Windows
