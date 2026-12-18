module

public import Erdos361.Certificates.T4Receivers.PairCensus

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the root branches for order 51 starting at label 5. -/
theorem rootSlice51_2 : rootSlice 51 11 5 2 =
    [106670621595745, 321077024803105, 291512871100705, 215650585298465, 72638738301985, 360923593212961, 106670625790017] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
