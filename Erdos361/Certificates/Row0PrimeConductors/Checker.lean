module

public import Erdos361.Certificates.Row0PrimeConductors.Rows

/-! # Exact checker for the row-zero prime conductor duals -/

@[expose] public section

namespace Erdos361.Certificates.Row0PrimeConductors

/-- A rank word, with zero-based ranks, and its nonnegative dual multiplier. -/
abbrev WeightedWord := List ℕ × NQ

/-- A claimed rank lower bound and its weighted rank words. -/
abbrev RankDual := NQ × List WeightedWord

/-- Sum a rational quantity over a list in kernel arithmetic. -/
def sum (f : WeightedWord → NQ) : List WeightedWord → NQ
  | [] => NQ.ofNat 0
  | row :: rows => NQ.add (f row) (sum f rows)

/-- Check the rank-word threshold. -/
def wordOK (p J : ℕ) (rs : List ℕ) : Bool :=
  !rs.isEmpty && rs.all (fun j => Nat.blt j J) &&
    Nat.ble (p - 1) (rs.foldr (fun j n => Nat.add (Nat.succ j) n) 0)

/-- Check that the weighted words load each rank at most once and that their weights sum to
at least the claimed lower bound. -/
def dualOK (p J : ℕ) (L : NQ) (rows : List WeightedWord) : Bool :=
  rows.all (fun r => wordOK p J r.1) &&
  (List.range J).all (fun j =>
    NQ.le (sum (fun (rs, w) => NQ.nsmul (rs.count j) w) rows) (NQ.ofNat 1)) &&
  NQ.le L (sum (fun r => r.2) rows)

/-- Check the onset envelope `(J + 1) s - δ / 2 - (1 - δ) L ≤ p B` at one onset `δ`. -/
def endpointOK (p J : ℕ) (s δ B L : NQ) : Bool :=
  NQ.le (NQ.add (NQ.nsmul (Nat.succ J) s) (NQ.mul δ L))
    (NQ.add (NQ.add (NQ.nsmul p B) (NQ.divNat δ 2)) L)

/-- Check one dual per rank below the three-slot cap, with both onset endpoints. -/
def primeOK (p : ℕ) (s C B : NQ) (duals : List RankDual) : Bool :=
  Nat.beq duals.length ((p - 2) / 3 + 1) &&
  ((List.range duals.length).zip duals).all (fun (J, L, rows) =>
    dualOK p J L rows && endpointOK p J s (NQ.ofNat 0) B L && endpointOK p J s C B L)

end Erdos361.Certificates.Row0PrimeConductors
