module

public import Erdos361.Exact.TenSideSmallRightRectCheck
public import Erdos361.Certificates.Row26Left.RectangleUpperData

/-! # Strict costs for the upper rectangles through seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row26Left.RectangleUpper

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ten_side_left_upper_checked :
    slabs.all (fun S => S.cells.all tenSideUpperOK) = true := by decide +kernel

end Erdos361.Reciprocal
