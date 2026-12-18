module

public import Erdos361.Certificates.T4Receivers.PairData.BranchSlice

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Search the second labels from 13 through 40 after the first label 2. -/
theorem deepSlice51_3 : branchSlice 51 10 13 28 (addLabel 51 2 initial) =
    [] := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
