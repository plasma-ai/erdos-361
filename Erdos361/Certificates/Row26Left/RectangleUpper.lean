module

public import Erdos361.Certificates.Row26Left.RectangleLow
public import Erdos361.Certificates.LevBranches.Checker
public import Mathlib.Data.Fin.VecNotation

/-! # The higher Apéry rectangles left of `7/23` -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RectangleUpper

open MovingCells RectangleLow

/-- A higher-band row uses one of the additional rated gates or a checked Lev suffix. -/
inductive UpperRule where
  | base (r : Rule)
  | tripled (i j : ℕ) (strength : Fin 4)
  | seven (i : ℕ)
  | donor (i : ℕ) (cap : NQ) (horizon : ℕ)

def rate (g : Fin 4) : ℚ := ![359 / 1000, 179 / 500, 89 / 250, 71 / 200] g
def width (g : Fin 4) : ℚ := ![1, 9 / 10, 4 / 5, 3 / 4] g

def upperCap : UpperRule → ℚ → ℚ → ℚ
  | .base r, s, a => cap r s a
  | .tripled i j g, s, a =>
    rate g * a + (if i = j then 1 else 1 / 2) * max 0 (2 * s - 1 / 3 - ((i : ℚ) + j + 1 / 3) * a)
  | .seven _, _, a => 4 / 25 * a
  | .donor _ c _, _, _ => c.val

def positiveUpper (n : ℕ) : UpperRule → List ℕ
  | .base r => positive n r
  | .tripled i j _ => [i, j]
  | .seven i => [i]
  | .donor i _ _ => List.range' i (n - i)

def negativeUpper : UpperRule → List ℕ
  | .base r => negative r
  | _ => []

def donorBox (B : Geometry) (i : ℕ) (c : NQ) (horizon : ℕ) : LevBranches.Box where
  s0 := B.s0
  s1 := B.s1
  a0 := B.a0
  a1 := B.a1
  clip := []
  rate := SQ.ofNat 0
  slope := SQ.ofNat 0
  intercept := SQ.ofNQ c
  top0 := SQ.ofNQ B.s1
  topS := SQ.ofNat 0
  topA := SQ.negate (SQ.ofNat i)
  divisor := 4620
  hmax := horizon
  stepped := true
  dropEight := false

def upperRuleOK (B : Geometry) : UpperRule → Bool
  | .base r => ruleOK B r
  | .tripled i j g => decide (i ≤ j ∧ j < B.bins ∧
      (g.val = 0 ∨ B.s1.val ≤ ((j : ℚ) + 1 + width g) * B.a0.val))
  | .seven i => decide (i < B.bins ∧ 7 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val ∧
      ((i = 6 ∧ B.a1.val ≤ 29 / 1000) ∨ (4 ≤ i ∧ 77 / 2000 ≤ B.a0.val)))
  | .donor i c horizon =>
    let D := donorBox B i c horizon
    D.extraOK && (List.range' 1 15).all D.stepOK &&
      decide (i ≤ B.bins ∧ 1 ≤ ((horizon : ℚ) + 1) * B.a0.val ∧ i * B.a1.val ≤ B.s1.val)

def upperRowOK (B : Geometry) (r : UpperRule × Row) : Bool :=
  letI : DecidableEq ℚ := fun _ _ => decidable_of_iff' _ Rat.eq_iff_mul_eq_mul
  upperRuleOK B r.1 &&
    decide (r.2.pos = positiveUpper B.bins r.1 ∧ r.2.neg = negativeUpper r.1 ∧
      r.2.cost00.val = upperCap r.1 B.s0.val B.a0.val ∧ r.2.cost01.val = upperCap r.1 B.s0.val B.a1.val ∧
      r.2.cost10.val = upperCap r.1 B.s1.val B.a0.val ∧ r.2.cost11.val = upperCap r.1 B.s1.val B.a1.val)

inductive UpperPlan where
  | shifted
  | dual (rows : List (UpperRule × Row))

structure UpperWitness where
  box : Geometry
  plan : UpperPlan

def UpperWitness.cell (W : UpperWitness) : Cell :=
  W.box.cell (match W.plan with | .shifted => [] | .dual rows => rows.map Prod.snd)

def UpperWitness.ok (W : UpperWitness) : Bool :=
  match W.plan with
  | .shifted => (List.range' 7 7).all (shiftedOK W.box (359 / 2000))
  | .dual rows => rows.all (upperRowOK W.box) && cellOK (W.box.cell (rows.map Prod.snd))

structure UpperSlab where
  lo : NQ
  hi : NQ
  cells : List UpperWitness

def UpperSlab.ok (S : UpperSlab) : Bool :=
  S.cells.all UpperWitness.ok &&
    scaleCover S.lo S.hi (NQ.ofFrac 39 1000) (S.cells.map UpperWitness.cell) (NQ.ofFrac 7 250)

end Erdos361.Certificates.Row26Left.RectangleUpper
