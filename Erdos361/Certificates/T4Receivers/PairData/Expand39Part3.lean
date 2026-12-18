module

public import Erdos361.Certificates.T4Receivers.PairData.Inventory39

/-! # Generated receiver pair census -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Check the exact mixed pairs at these order-39 sum supports. -/
theorem expandSlice39_3 : ([36578927137, 77386097793, 515398107137] : List ℕ).all (fun c =>
    checkPairs 39 11 10 c rawPairs39) = true := by
  decide +kernel

end Erdos361.Certificates.T4Receivers
