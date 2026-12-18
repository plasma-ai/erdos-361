module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalChecker

/-! # Small prime exceptional support tests -/

@[expose] public section

namespace Erdos361.A15

/-- Two supports at order thirteen use an additional word charge. -/
def thirteenDoubledRepair (T E : List ℕ) : Bool :=
  (T == [0, 8, 9, 10, 11, 12]) && ((E == [9, 10, 11, 12]) || (E == [8, 9, 10, 11, 12]))

/-- One support at order seventeen uses an additional word charge. -/
def seventeenDoubledRepair (T E : List ℕ) : Bool :=
  (T == [0, 10, 11, 12, 13, 14, 15, 16]) && (E == [12, 13, 14, 15, 16])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
/-- The full normalized order-thirteen census. -/
theorem checked_thirteen_doubled :
    checkExceptionalDoubledTargetWith 13 1 thirteenDoubledRepair = true := by
  decide +kernel

end Erdos361.A15
