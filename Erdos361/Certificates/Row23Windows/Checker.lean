module

public import Erdos361.Certificates.T7Windows.Checker

/-! # Exact rectangle certificates for the two Row 23 window bounds -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

open T7Windows.Kernel

inductive Claim where
  | five
  | seven
  deriving DecidableEq

inductive Layout where
  | unshifted
  | length
  | half
  deriving DecidableEq

/-- The chosen window count, shell estimate, budget branch and prefix estimate. -/
structure Witness where
  last : ℕ
  layout : Layout
  tailBudget : Bool
  sitePrefix : Bool

/-- The closed rectangle has a cutoff axis and a minimum-scale axis. -/
structure Box where
  sLo : NQ
  sHi : NQ
  aLo : NQ
  aHi : NQ

def Box.leftScale (b : Box) (k : NQ) : Box := { b with aHi := k }
def Box.rightScale (b : Box) (k : NQ) : Box := { b with aLo := k }
def Box.leftCutoff (b : Box) (k : NQ) : Box := { b with sHi := k }
def Box.rightCutoff (b : Box) (k : NQ) : Box := { b with sLo := k }

def topQ (w : Witness) (s a : NQ) : NQ :=
  if w.layout = .unshifted then s else
    let budget := if w.tailBudget then
      NQ.add ⟨23, 49⟩ (NQ.divNat (NQ.nsmul 3 a) 2)
    else NQ.divNat (NQ.add (NQ.ofNat 1) a) 2
    NQ.divNat (NQ.add budget (NQ.nsmul w.last a)) 2

def shellQ (w : Witness) (s a τ : NQ) : NQ :=
  match w.layout with
  | .unshifted => NQ.ofNat 0
  | .length => NQ.tsub s τ
  | .half => NQ.divNat a 2

def rateQ (claim : Claim) (w : Witness) : NQ :=
  match claim with
  | .five =>
    let base := NQ.nsmul (w.last + 1) ⟨3, 10⟩
    if w.layout = .unshifted then NQ.tsub base ⟨1, 142⟩ else base
  | .seven => NQ.divNat (NQ.ofNat (w.last + 1)) 4

def levQZero (h : NQ) : NQ :=
  if NQ.lt (NQ.ofNat 0) h then NQ.max (levQ h (NQ.ofNat 1)) (NQ.divNat h 16) else NQ.ofNat 0

def prefixQ (w : Witness) (a τ : NQ) : NQ :=
  if w.sitePrefix then NQ.tsub τ (NQ.nsmul (w.last + 2) a) else
    levQZero (NQ.tsub τ (NQ.nsmul (w.last + 1) a))

def prefixOK (w : Witness) (a τ : NQ) : Bool :=
  let h := NQ.tsub τ (NQ.nsmul (w.last + 1) a)
  if w.sitePrefix || !(NQ.lt (NQ.ofNat 0) h) then true else levIndexOK h (NQ.ofNat 1)

def costQ (claim : Claim) (w : Witness) (s a τ : NQ) : NQ :=
  NQ.add (NQ.add (shellQ w s a τ) (NQ.mul (rateQ claim w) a)) (prefixQ w a τ)

/-- The bottom, top, pair, shell and prefix gates and the cost at one corner. -/
def cornerOK (claim : Claim) (w : Witness) (s a : NQ) : Bool :=
  let τ := topQ w s a
  NQ.le (NQ.nsmul w.last a) τ &&
  NQ.le τ (NQ.add s a) &&
  NQ.le (NQ.nsmul 4 τ) (NQ.add (NQ.ofNat 1) (NQ.nsmul (2 * w.last + 1) a)) &&
  (if claim = .seven then
    NQ.le (NQ.nsmul 4 τ) (NQ.add ⟨23, 24⟩ (NQ.nsmul (2 * w.last + 3) a))
   else true) &&
  (if w.layout = .half then NQ.le s (NQ.add τ a) else true) &&
  prefixOK w a τ &&
  NQ.le (NQ.add (NQ.nsmul 11 (costQ claim w s a τ)) (NQ.ofNat 1)) (NQ.nsmul 5 s)

def indexOK (claim : Claim) (w : Witness) : Bool :=
  if claim = .five ∧ w.layout = .unshifted then Nat.ble 1 w.last else true

/-- An affine gate or convex cost is checked at all four corners. -/
def cellOK (claim : Claim) (b : Box) (w : Witness) : Bool :=
  indexOK claim w &&
    cornerOK claim w b.sLo b.aLo && cornerOK claim w b.sLo b.aHi &&
    cornerOK claim w b.sHi b.aLo && cornerOK claim w b.sHi b.aHi

/-- A split tree covers its closed rectangle on both sides of every split. -/
inductive Tree where
  | leaf (w : Witness)
  | scale (mid : NQ) (left right : Tree)
  | cutoff (mid : NQ) (left right : Tree)

def treeOK (claim : Claim) (b : Box) : Tree → Bool
  | .leaf w => cellOK claim b w
  | .scale k left right =>
    NQ.le b.aLo k && NQ.le k b.aHi &&
      treeOK claim (b.leftScale k) left && treeOK claim (b.rightScale k) right
  | .cutoff k left right =>
    NQ.le b.sLo k && NQ.le k b.sHi &&
      treeOK claim (b.leftCutoff k) left && treeOK claim (b.rightCutoff k) right

end Erdos361.Certificates.Row23Windows
