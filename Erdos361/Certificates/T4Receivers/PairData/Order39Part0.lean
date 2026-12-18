module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 39 starting at label 1. -/
theorem rootSlice39_0 : rootSlice 39 8 1 6 =
    [182536111445, 137791318037, 17737846949, 137791449093, 36578796081, 77385966737, 73589328017, 36793553169, 26050955361, 36578927137] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
