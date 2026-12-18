module

public import Erdos361.Certificates.Row26Left.RectangleRightLowData
public import Erdos361.Certificates.Row26Right.RectangleUpperData

/-!
# Strict comparisons for the two final rectangle slabs at 11/36

For dual witnesses keep the rows and replace the benchmark by a
constant just below 1/18. For shifted witnesses check the endpoint
of each allocation where its affine cost is largest.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow
open Certificates.Row26Left.RectangleUpper

def joinDualCell (c : Cell) : Cell :=
  { c with slope := SQ.ofNat 0, intercept := SQ.ofNQ (NQ.ofFrac 55555555 1000000000) }

def joinShiftOK (B : Geometry) (θ : ℚ) : Bool :=
  (List.range' 7 7).all fun k =>
    decide (11 / 36 < (k : ℚ) * B.a0.val ∨ ((k : ℚ) + 1) * B.a1.val ≤ 11 / 36 ∨
      leanCost θ k B.a1.val < 1 / 18 ∨ trimCost θ k (11 / 36) B.a0.val < 1 / 18)

def joinLowerOK (W : Witness) : Bool :=
  match W.plan with
  | .shifted => joinShiftOK W.box (24 / 133)
  | .dual rows => cellOK (joinDualCell (W.box.cell (rows.map Prod.snd)))

def joinUpperOK (W : UpperWitness) : Bool :=
  match W.plan with
  | .shifted => joinShiftOK W.box (359 / 2000)
  | .dual rows => cellOK (joinDualCell (W.box.cell (rows.map Prod.snd)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem joinLowerOK_checked :
    Row26Left.RectangleRightLow.slab7.cells.all joinLowerOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem joinUpperOK_checked :
    Row26Right.RectangleUpper.slab9.cells.all joinUpperOK = true := by decide +kernel

end Erdos361.Reciprocal
