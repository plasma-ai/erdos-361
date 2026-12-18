module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 51 starting at label 7. -/
theorem rootSlice51_3 : rootSlice 51 11 7 2 =
    [1152494887551361, 321077028997377] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
