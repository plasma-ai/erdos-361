module

public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Base

/-! # Order-nineteen support batch beginning at 128 -/

@[expose] public section

namespace Erdos361.A15

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
/-- The exceptional support batch beginning at index 128 passes the width check. -/
theorem checked_nineteen_batch_128 : checkNineteenDoubledBatch 128 = true := by
  decide +kernel

end Erdos361.A15
