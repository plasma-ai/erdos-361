module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 51 starting at label 37. -/
theorem rootSlice51_10 : rootSlice 51 11 37 3 =
    [] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
