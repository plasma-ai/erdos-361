module

public import Erdos361.Exact.TenSideSmallLowRectDual
public import Erdos361.Certificates.Row26Left.RectangleLowData
public import Erdos361.Certificates.Row26Left.RectangleRightLowData

/-! # Strict dual checks for both lower rectangle covers -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow

def tenLowOK (W : Witness) : Bool :=
  match W.plan with
  | .shifted => true
  | .dual rows => cellOK (tenSideCell (W.box.cell (rows.map Prod.snd)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_lower_left_checked :
    slabs.all (fun B => B.cells.all tenLowOK) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_lower_right_checked :
    Row26Left.RectangleRightLow.slabs.all (fun B => B.cells.all tenLowOK) = true := by decide +kernel

end Erdos361.Reciprocal
