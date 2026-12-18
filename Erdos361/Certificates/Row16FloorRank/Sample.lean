module

public import Erdos361.Certificates.Row16FloorRank.Checker

/-! # The first floor-rounded cutoff block -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRank

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The first block covers 12 cells at all 15 finite orders. -/
theorem floor_block_zero_ok : blockOK 0 = true := by decide +kernel

end Erdos361.Certificates.Row16FloorRank
