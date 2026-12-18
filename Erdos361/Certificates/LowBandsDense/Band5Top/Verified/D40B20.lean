module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 40 and target 20 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem check40_20 : check 40 20 (List.range' 1 39) = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Top
