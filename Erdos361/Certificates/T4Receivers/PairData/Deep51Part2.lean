module

public import Erdos361.Certificates.T4Receivers.PairData.BranchSlice

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Search the second labels from 8 through 12 after the first label 2. -/
theorem deepSlice51_2 : branchSlice 51 10 8 5 (addLabel 51 2 initial) =
    [23101023726085] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
