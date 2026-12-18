module

public import Erdos361.Exact.TenSideSmallRightRectCheck
public import Erdos361.Certificates.Row26Right.RectangleUpperData

/-! # Strict certificates for the upper rectangles above 7/23 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row26Right.RectangleUpper

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_right_checked :
    rightSlabs.all (fun slab => slab.cells.all tenSideUpperOK) = true := by
  decide +kernel

end Erdos361.Reciprocal
