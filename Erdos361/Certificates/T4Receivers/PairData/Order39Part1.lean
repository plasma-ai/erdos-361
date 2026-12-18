module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 39 starting at label 7. -/
theorem rootSlice39_1 : rootSlice 39 8 7 6 =
    [77386097793] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
