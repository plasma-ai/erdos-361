module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 51 starting at label 31. -/
theorem rootSlice51_9 : rootSlice 51 11 31 6 =
    [] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
