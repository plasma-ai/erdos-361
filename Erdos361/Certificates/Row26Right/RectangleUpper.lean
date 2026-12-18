module

public import Erdos361.Certificates.Row26Left.RectangleUpper

/-! # Right Apéry rectangles from `7/250` to `1/25` -/

@[expose] public section

namespace Erdos361.Certificates.Row26Right.RectangleUpper

open MovingCells Row26Left.RectangleLow Row26Left.RectangleUpper

/-- The two sevenfold rows use the sixth displacement early and the fourth or later displacement
at the high end of the band. -/
def rightRuleOK (B : Geometry) : UpperRule → Bool
  | .seven i => decide (i < B.bins ∧ 7 * (B.s1.val - i * B.a0.val) ≤ 1 + B.a0.val ∧
      ((i = 6 ∧ B.a1.val ≤ 3 / 100) ∨ (4 ≤ i ∧ 77 / 2000 ≤ B.a0.val)))
  | r => upperRuleOK B r

def rightRowOK (B : Geometry) (r : UpperRule × Row) : Bool :=
  letI : DecidableEq ℚ := fun _ _ => decidable_of_iff' _ Rat.eq_iff_mul_eq_mul
  rightRuleOK B r.1 &&
    decide (r.2.pos = positiveUpper B.bins r.1 ∧ r.2.neg = negativeUpper r.1 ∧
      r.2.cost00.val = upperCap r.1 B.s0.val B.a0.val ∧ r.2.cost01.val = upperCap r.1 B.s0.val B.a1.val ∧
      r.2.cost10.val = upperCap r.1 B.s1.val B.a0.val ∧ r.2.cost11.val = upperCap r.1 B.s1.val B.a1.val)

def rightWitnessOK (W : UpperWitness) : Bool :=
  match W.plan with
  | .shifted => (List.range' 7 7).all (shiftedOK W.box (359 / 2000))
  | .dual rows => rows.all (rightRowOK W.box) && cellOK (W.box.cell (rows.map Prod.snd))

def rightSlabOK (S : UpperSlab) : Bool :=
  S.cells.all rightWitnessOK &&
    scaleCover S.lo S.hi (NQ.ofFrac 1 25) (S.cells.map UpperWitness.cell) (NQ.ofFrac 7 250)

end Erdos361.Certificates.Row26Right.RectangleUpper
