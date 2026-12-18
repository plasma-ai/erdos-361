module

public import Erdos361.Exact.TenSideSmallLowRectDual
public import Erdos361.Certificates.Row26Left.RectangleUpper

/-! # A strict margin for the shifted rectangle allocations -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.MovingCells
open Certificates.Row26Left.RectangleLow
open Certificates.Row26Left.RectangleUpper

/-- Check both allocations with the per-window rate raised slightly. -/
def tenSideShiftOK (B : Geometry) (θ : ℚ) : Bool :=
  decide (θ + 1 / 10 ^ 12 ≤ 24 / 133) &&
    (List.range' 7 7).all (shiftedOK B (θ + 1 / 10 ^ 12))

def tenSideUpperOK (W : UpperWitness) : Bool :=
  match W.plan with
  | .shifted => tenSideShiftOK W.box (359 / 2000)
  | .dual rows => cellOK (tenSideCell (W.box.cell (rows.map Prod.snd)))

end Erdos361.Reciprocal
