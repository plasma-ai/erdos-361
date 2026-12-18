module

public import Erdos361.Certificates.Row15Cells.Affine
public import Erdos361.Certificates.Row16R40Rates.Sound
public import Erdos361.UpperBound.Rows.Row16.R40Pair

/-! # Kernel checks for the positive-minimum R40 donor and matching cells -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row15Cells (Affine)

/-- A contiguous run of windows assigned the same pure arity. -/
structure SoloRun where
  /-- First window in the run. -/
  start : ℕ
  /-- Number of windows in the run. -/
  count : ℕ
  /-- Common pure arity. -/
  arity : ℕ

/-- Two windows assigned a single paired rate. -/
structure PairSlot where
  /-- First index. -/
  first : ℕ
  /-- Second index. -/
  second : ℕ
  /-- Paired arity. -/
  arity : ℕ

/-- The witness on one positive minimum-scale interval. -/
structure Cell where
  /-- Left minimum-scale endpoint. -/
  lo : NQ
  /-- Right minimum-scale endpoint. -/
  hi : NQ
  /-- Top of the count after possibly removing the sliver. -/
  top : NQ
  /-- Retained prefix cutoff, or zero in the whole-prefix case. -/
  p : NQ
  /-- Certified upper cost of the retained prefix. -/
  prefixCost : NQ
  /-- Certified upper cost of the sliver. -/
  sliverCost : NQ
  /-- Number of triple windows covering the sliver, or zero for its physical width. -/
  sliverSteps : ℕ
  /-- Number of windows removed before the final donor. -/
  count : ℕ
  /-- The contiguous groups of unpaired windows. -/
  runs : List SoloRun
  /-- The paired windows. -/
  pairs : List PairSlot
  /-- The arity and gate choice for each of the ten translated Lev types. -/
  donor : List (ℕ × ℕ)

/-- Rational equality through the kernel's nonnegative comparison. -/
def equalQ (p q : NQ) : Bool := p.le q && q.le p

/-- The benchmark at the left cutoff endpoint. -/
def rampQ (s : NQ) : NQ := ((s.nsmul 2).tsub (NQ.ofFrac 1 6)).divNat 7

/-- The paired rate in kernel rational form. -/
def pairedRate (h : ℕ) : NQ :=
  let q := Erdos361.Row16.pairRateFraction h
  NQ.ofFrac q.1 q.2

/-- The total rate of a list of solo runs. -/
def soloRate : List SoloRun → NQ
  | [] => NQ.ofNat 0
  | r :: rs => (NQ.nsmul r.count (Row16R40Rates.rate r.arity)).add (soloRate rs)

/-- The total rate of a list of pairs. -/
def pairedTotal : List PairSlot → NQ
  | [] => NQ.ofNat 0
  | p :: ps => (pairedRate p.arity).add (pairedTotal ps)

/-- The total charged window rate. -/
def Cell.rate (c : Cell) : NQ := (soloRate c.runs).add (pairedTotal c.pairs)

/-- The whole prefix is used exactly when the retained cutoff is zero. -/
def Cell.retain (c : Cell) : Bool := Nat.beq c.p.num 0

/-- The lower physical endpoint of the final donor. -/
def Cell.leftForm (c : Cell) : Affine := cond c.retain Affine.arg (Affine.constant c.p)

/-- The upper physical endpoint after removing complete windows. -/
def Cell.rightForm (c : Cell) : Affine :=
  (Affine.constant c.top).sub (Affine.arg.nsmul c.count)

/-- The remaining target mass after charging the prefix, sliver, and windows. -/
def Cell.massForm (c : Cell) (lower : NQ) : Affine :=
  (((Affine.constant (rampQ lower)).sub (Affine.constant c.prefixCost)).sub
    (Affine.constant c.sliverCost)).sub (Affine.arg.mul c.rate)

/-- Boolean membership of one index in a solo run. -/
def inRun (i : ℕ) (r : SoloRun) : Bool :=
  Nat.ble r.start i && Nat.blt i (Nat.add r.start r.count)

/-- Boolean membership of one index in a pair. -/
def inPair (i : ℕ) (p : PairSlot) : Bool := Nat.beq i p.first || Nat.beq i p.second

/-- Verify the pure budget at the first index, which also bounds the other windows of the run. -/
def runOK (c : Cell) (r : SoloRun) : Bool :=
  Nat.blt 0 r.count && Nat.ble (Nat.add r.start r.count) c.count &&
    Nat.ble 3 r.arity && Nat.ble r.arity 15 &&
    (c.top.nsmul r.arity).lt ((NQ.ofNat 1).add (c.lo.nsmul (Nat.succ (Nat.mul r.arity r.start))))

/-- Verify the paired budget throughout the minimum cell. -/
def pairOK (c : Cell) (p : PairSlot) : Bool :=
  Nat.blt p.first p.second && Nat.blt p.second c.count && Nat.ble 2 p.arity && Nat.ble p.arity 9 &&
    (c.top.nsmul (Nat.mul 2 p.arity)).lt
      ((NQ.ofNat 1).add (c.lo.nsmul (Nat.succ (Nat.mul p.arity (Nat.add p.first p.second)))))

/-- Each removed index is owned once by a solo run or a pair. -/
def ownershipOK (c : Cell) : Bool :=
  (List.range c.count).all fun i =>
    Nat.beq (Nat.add (c.runs.filter (inRun i)).length (c.pairs.filter (inPair i)).length) 1

/-- Cover the sliver by its own physical width or by disjoint triple windows. -/
def sliverOK (upper : NQ) (c : Cell) : Bool :=
  if Nat.beq c.sliverSteps 0 then upper.le (c.top.add c.sliverCost)
  else upper.le (c.top.add (c.lo.nsmul c.sliverSteps)) &&
    ((Row16R40Rates.rate 3).mul (c.hi.nsmul c.sliverSteps)).le c.sliverCost

/-- The ten possible translated Lev types. -/
def types : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1)]

/-- The strict left landing inequality as a positive affine difference. -/
def leftGate (retain : Bool) (v b z : Affine) (d k h : ℕ) : Affine :=
  if retain then
    ((Affine.constant (NQ.ofNat 1)).add (z.nsmul (Nat.mul (Nat.mul k (Nat.succ k)) d))).sub
      ((v.nsmul (Nat.sub h (Nat.mul 2 k))).add (b.nsmul (Nat.mul 2 k)))
  else
    ((Affine.constant (NQ.ofNat 1)).add (z.nsmul (Nat.mul (Nat.mul k (Nat.succ (Nat.sub h k))) d))).sub
      (b.nsmul h)

/-- The strict alternative after the left landing inequality. -/
def afterOK (v b z : Affine) (lo hi : NQ) (d k h mode : ℕ) : Bool :=
  match mode with
  | 0 => (((v.nsmul h).add (z.nsmul (Nat.mul (Nat.mul k (Nat.succ (Nat.sub h k))) d))).sub
      (Affine.constant (NQ.ofNat 1))).checkLT lo hi
  | 1 => Nat.ble (Nat.mul 4 k) h &&
      ((z.nsmul (Nat.mul (Nat.mul k (Nat.add (Nat.sub h (Nat.mul 2 k)) 2)) d)).sub
        (Affine.arg.nsmul d)).checkLT lo hi
  | 2 => Nat.blt h (Nat.mul 4 k) &&
      ((z.nsmul (Nat.mul (Nat.mul (Nat.sub h (Nat.mul 2 k)) (Nat.succ k)) d)).sub
        (Affine.arg.nsmul d)).checkLT lo hi
  | 3 => Nat.blt h (Nat.mul 4 k) &&
      (((z.nsmul (Nat.mul (Nat.mul (Nat.mul 2 k) (Nat.succ k)) d)).sub
        ((b.sub v).nsmul (Nat.sub (Nat.mul 4 k) h))).sub (Affine.arg.nsmul d)).checkLT lo hi
  | _ => false

/-- A packing certificate or an arity with checked strict landing and width gates. -/
def typeOK (retain : Bool) (v b z : Affine) (lo hi : NQ) (dk witness : ℕ × ℕ) : Bool :=
  let (d, k) := dk
  let (h, mode) := witness
  if Nat.beq h 0 then Nat.beq mode 0 && ((z.nsmul (Nat.mul d k)).sub (b.sub v)).checkLT lo hi
  else Nat.ble (Nat.mul 2 k) h && Nat.beq (Nat.mod h d) 0 &&
    (leftGate retain v b z d k h).checkLT lo hi && afterOK v b z lo hi d k h mode

/-- Verify the mass and all ten donor gates on the closed minimum cell. -/
def donorOK (lower : NQ) (c : Cell) : Bool :=
  let v := c.leftForm
  let b := c.rightForm
  let z := c.massForm lower
  Nat.beq c.donor.length types.length && z.checkLT c.lo c.hi &&
    ((z.nsmul 6).sub (b.sub v)).checkLT c.lo c.hi &&
    (types.zip c.donor).all fun p => typeOK c.retain v b z c.lo c.hi p.1 p.2

/-- Check one positive minimum-scale cell and its compressed matching. -/
def Cell.check (lower upper : NQ) (c : Cell) : Bool :=
  c.lo.le c.hi && c.top.le upper && sliverOK upper c &&
    (c.retain || c.hi.lt c.p) &&
    (c.hi.nsmul (Nat.succ c.count)).le c.top && (c.p.add (c.hi.nsmul c.count)).le c.top &&
    c.runs.all (runOK c) && c.pairs.all (pairOK c) && ownershipOK c && donorOK lower c

/-- The ordered cell intervals have no gaps between the first and final endpoint. -/
def checkChain (start finish : NQ) : List Cell → Bool
  | [] => equalQ start finish
  | c :: cells => equalQ start c.lo && checkChain c.hi finish cells

end Erdos361.Certificates.Row16R40Cells
