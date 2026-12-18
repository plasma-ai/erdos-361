module

public import Erdos361.Certificates.T4Receivers.PairData.Inventory51

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Check the exact mixed pairs at these order-51 sum supports. -/
theorem expandSlice51_15 : ([2181431202676737] : List ℕ).all (fun c =>
    checkPairs 51 14 13 c rawPairs51) = true := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
