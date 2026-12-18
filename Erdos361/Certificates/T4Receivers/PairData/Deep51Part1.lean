module

public import Erdos361.Certificates.T4Receivers.PairData.BranchSlice

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Search the second labels from 5 through 7 after the first label 2. -/
theorem deepSlice51_1 : branchSlice 51 10 5 3 (addLabel 51 2 initial) =
    [72654221086885, 72654225281157] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
