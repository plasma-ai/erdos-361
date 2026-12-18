module

public import Erdos361.Certificates.Cert6D.Bounded
public import Erdos361.Certificates.Cert6D.Large

/-!
# Kernel checker for the rank orders of the row 24 pair cap

The gap-4 pair cap at the period `x_n` bounds the saturated pairs at orders `e ≥ 17` by the
bounded-order and integral rank envelopes at cutoff `s`, target `(5s - 1)/11`, least scale `lo`
and tail ceiling `C`. The rank witnesses `Cert6D.indices` and `Cert6D.rankBands` do not depend
on `s`. The checkers apply the tests of `Cert6D.boundsOK` and `Cert6D.bandsOK` with the cutoff
`s` and target `t` as parameters. Both envelopes are affine in `s`, so a check at both ends of
the ramp `61/140 ≤ s ≤ 4/9` holds on the whole ramp.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapRanks

open Cert6D

/-- Compare the two sides of the prefix bound at cutoff `s`, with all costs on the right. -/
def prefixOK (s lo budget paired : NQ) (ν r : ℕ) (charge : NQ) : Bool :=
  NQ.le (NQ.nsmul (Nat.succ ν) s)
    (NQ.add (NQ.add (NQ.add budget lo) charge) (NQ.nsmul (Nat.sub ν r) paired))

/-- Check the bounded-order envelope at cutoff `s` and target `t` at every occupied prefix
size, as `Cert6D.boundsOK` does at `11/26`. -/
def boundsOK (s t lo C : NQ) (i : Index) : Bool :=
  let ell := NQ.tsub (NQ.ofNat 1) C
  let paired := rankLower lo ell 2
  let budget := NQ.nsmul i.e t
  (charges lo ell i).zipIdx.all fun (charge, r) =>
    let other := Nat.sub (Nat.sub i.q0 r) 1
    Nat.blt i.q0 (Nat.succ (Nat.mul 2 r)) ||
      (prefixOK s lo budget paired r r charge &&
        (Nat.blt (rankCount i.e) other || prefixOK s lo budget paired other r charge))

/-- The shape of an index and its bounded-order envelope at cutoff `s` and target `t`. -/
def rankOK (s t lo C : NQ) (i : Index) : Bool :=
  Nat.ble (Nat.succ (rankCount i.e)) i.q0 && Nat.beq i.arities.length (rankCount i.e) &&
    NQ.le C (NQ.ofNat 1) && boundsOK s t lo C i

/-- The height at cutoff `s` of a rectangle bounding the width integrand. -/
def bandWidth (s lo C : NQ) (k : ℕ) : NQ :=
  NQ.tsub s (NQ.max lo (NQ.divNat (NQ.tsub (NQ.ofNat 1) C) k))

/-- The integral envelope at cutoff `s`, with the supplied upper bound on its integral. -/
def bandScore (s lo C z area : NQ) : NQ :=
  NQ.add (NQ.add (NQ.divNat (NQ.tsub s lo) 201) area)
    (NQ.mul (NQ.tsub (NQ.ofFrac 5 9) (NQ.nsmul 2 z))
      (NQ.tsub s (NQ.divNat (NQ.tsub (NQ.ofNat 1) C) 2)))

/-- Check both ends of each rectangle against the target `t` and continuity of the domain
through the last knot, as `Cert6D.bandsOK` does at `11/26`. -/
def bandsOK (s t lo C : NQ) : NQ → NQ → List Band → Bool
  | left, area, [] => NQ.le rankEnd left && NQ.le left rankEnd &&
      NQ.le (bandScore s lo C left area) t
  | left, area, band :: bands =>
    let next := NQ.add area (NQ.mul (NQ.tsub band.right left) (bandWidth s lo C band.arity))
    NQ.le left band.right && NQ.le band.right rankEnd &&
      (Nat.beq band.arity 0 || breakpointOK band.arity left) &&
      NQ.le (bandScore s lo C left area) t &&
      NQ.le (bandScore s lo C band.right next) t &&
      bandsOK s t lo C band.right next bands

end Erdos361.Certificates.Row24CapRanks
