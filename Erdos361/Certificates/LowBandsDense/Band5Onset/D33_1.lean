module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 33, part 1. -/
def entries33_1 : List Entry := [
  ((33, 3, 30, 3759932801), some (.dual false 60 [(.shifted [19, 29, 29, 31], 12), (.shifted [18, 30, 30, 30], 5), (.shifted [8, 18, 18, 31], 18), (.shifted [8, 8, 29, 30], 6), (.shifted [7, 19, 19, 30], 9), (.shifted [7, 18, 20, 30], 30), (.shifted [7, 7, 10, 18], 30), (.onset 0, 20), (.strip 31, 15), (.box 30, 60), (.strip 29, 15), (.strip 20, 15), (.strip 19, 15), (.strip 18, 15), (.strip 10, 15), (.strip 8, 15), (.strip 7, 15), (.half 0, 20), (.strip 0, 10)])),
  ((33, 3, 30, 3759670657), some (.dual false 4 [(.shifted [20, 29, 29, 30], 2), (.shifted [19, 29, 29, 31], 2), (.closure [10, 10], 1), (.shifted [7, 8, 30, 30], 1), (.shifted [7, 7, 8, 20], 1), (.onset 0, 2), (.strip 31, 1), (.box 30, 4), (.strip 29, 1), (.strip 20, 1), (.strip 19, 1), (.strip 10, 1), (.strip 8, 1), (.strip 7, 1), (.strip 0, 1)])),
  ((33, 3, 30, 8054899073), some (.dual false 12 [(.shifted [20, 29, 29, 30], 6), (.shifted [19, 29, 30, 30], 3), (.shifted [19, 29, 29, 31], 1), (.shifted [8, 19, 19, 29], 1), (.shifted [8, 18, 18, 31], 5), (.shifted [7, 7, 29, 32], 6), (.onset 0, 4), (.strip 32, 3), (.strip 31, 3), (.box 30, 12), (.strip 29, 3), (.strip 20, 3), (.strip 19, 3), (.strip 18, 3), (.strip 8, 3), (.strip 7, 3), (.half 0, 4), (.strip 0, 2)])),
  ((33, 3, 30, 8054636929), some (.dual false 32 [(.closure [31, 32], 1), (.closure [32, 32], 1), (.shifted [20, 29, 29, 30], 11), (.shifted [19, 29, 29, 31], 16), (.shifted [7, 8, 30, 30], 11), (.shifted [7, 7, 29, 32], 13), (.shifted [7, 7, 8, 20], 5), (.strip 32, 8), (.strip 31, 8), (.box 30, 32), (.strip 29, 8), (.strip 20, 8), (.strip 19, 8), (.strip 8, 8), (.strip 7, 8), (.half 0, 32)])),
  ((33, 3, 32, 7516438529), some (.split 0 (.dual false 112 [(.closure [32, 32], 52), (.closure [17, 17], 56), (.shifted [16, 16, 16, 16, 16, 30, 30, 30], 21), (.shifted [15, 31, 31, 31, 31, 31], 20), (.closure [15, 16, 32], 7), (.shifted [15, 15, 15, 15, 15, 15, 15, 32], 1), (.shifted [14, 14, 14, 14, 15], 14), (.box 32, 112), (.box 31, 48), (.strip 30, 28), (.box 17, 112), (.box 16, 112), (.box 15, 48), (.pair 15 31, 64), (.strip 14, 28), (.sparseHalf 0, 112)]) (.dual false 7452 [(.closure [31, 32], 972), (.closure [32, 32], 3240), (.onset 16, 405), (.shifted [14, 30, 30, 30], 324), (.shifted [14, 14, 14, 31, 31], 1134), (.box 32, 7452), (.box 16, 405), (.strip 14, 1863), (.denseHalf 0, 2730), (.zero [17, 17, 17, 17, 17, 17], 1242), (.zero [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 261), (.zero [15, 31, 31, 31, 31, 31, 31], 1242), (.zero [15, 30, 30, 30, 30], 1702), (.zero [15, 15, 15, 15, 15, 15, 15, 30], 644)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 33, part 1, pass the exact check. -/
theorem checked33_1 : entries33_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
