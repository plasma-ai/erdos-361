module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 39 and target 3 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem check39_3 : check 39 3 (List.range' 1 38) = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Top
