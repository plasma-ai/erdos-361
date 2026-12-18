module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 51 starting at label 19. -/
theorem rootSlice51_7 : rootSlice 51 11 19 6 =
    [2181431202676737] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
