module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 25, part 1. -/
def entries25_1 : List Entry := [
  ((25, 5, 19, 532675), some (.split 0 (.dual false 4 [(.onset 19, 2), (.closure [6, 6], 1), (.closure [1, 19], 2), (.box 19, 4), (.pair 7 13, 4), (.strip 6, 1), (.strip 1, 1), (.sparseHalf 0, 4)]) (.dual false 20 [(.denseHalf 0, 8), (.zero [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], 1), (.zero [7, 7, 7, 7, 13, 13, 13, 13], 3), (.zero [6, 6, 6, 6, 6], 4), (.zero [1, 1, 7, 7, 7, 7], 2), (.zero [1, 1, 1, 1, 13, 13], 4)]))),
  ((25, 5, 19, 1581251), some (.dual false 448 [(.shifted [19, 19, 19, 20, 20, 20], 90), (.shifted [7, 7, 7, 7, 13, 13, 13], 56), (.closure [6, 6], 112), (.closure [1, 19], 172), (.shifted [1, 13, 13, 13, 13, 13, 13, 13], 40), (.shifted [1, 1, 1, 1, 19, 19], 3), (.onset 0, 196), (.strip 20, 49), (.box 19, 448), (.box 13, 448), (.strip 7, 112), (.strip 6, 112), (.strip 1, 112), (.box 0, 196), (.pair 0 20, 252)])),
  ((25, 5, 23, 10486037), some (.dual false 40 [(.shifted [21, 23, 23, 23, 23, 23, 23], 5), (.shifted [21, 21, 21, 23, 23], 5), (.closure [4, 8], 4), (.shifted [2, 8, 8, 8, 8], 4), (.closure [2, 4], 36), (.onset 0, 40), (.box 23, 40), (.strip 21, 10), (.strip 8, 10), (.box 4, 40), (.box 2, 40), (.box 0, 40)])),
  ((25, 5, 23, 25280897), some (.dual false 8 [(.closure [16, 16], 1), (.shifted [14, 23, 23, 24], 1), (.shifted [14, 14, 15, 16], 2), (.shifted [8, 14, 14, 23], 4), (.shifted [7, 14, 15, 23], 2), (.shifted [7, 14, 14, 24], 3), (.strip 24, 2), (.box 23, 8), (.strip 16, 2), (.strip 15, 2), (.strip 14, 2), (.strip 8, 2), (.strip 7, 2), (.half 0, 8)])),
  ((25, 5, 23, 25248129), some (.dual false 4 [(.shifted [14, 23, 23, 24], 2), (.closure [8, 16], 2), (.shifted [7, 14, 14, 24], 2), (.onset 0, 2), (.strip 24, 1), (.box 23, 4), (.strip 16, 1), (.strip 14, 1), (.strip 8, 1), (.strip 7, 1), (.strip 0, 1)])),
  ((25, 5, 23, 29426049), some (.dual false 12 [(.closure [23, 24], 1), (.shifted [16, 22, 23, 23], 4), (.shifted [16, 22, 22, 24], 5), (.closure [8, 8], 3), (.shifted [7, 7, 22, 23], 3), (.onset 0, 6), (.strip 24, 3), (.box 23, 12), (.strip 22, 3), (.strip 16, 3), (.strip 8, 3), (.strip 7, 3), (.strip 0, 3)])),
  ((25, 5, 24, 32505859), some (.dual false 64 [(.closure [23, 23, 24], 17), (.closure [21, 24], 8), (.shifted [22, 22, 22, 22, 23, 23, 23], 8), (.shifted [21, 21, 21, 21, 23], 6), (.shifted [20, 20, 20, 24, 24, 24], 13), (.closure [1, 1], 16), (.onset 0, 28), (.box 24, 64), (.box 23, 64), (.strip 22, 16), (.strip 21, 16), (.strip 20, 7), (.strip 1, 16), (.box 0, 28), (.pair 0 20, 36)])),
  ((25, 5, 24, 31457283), some (.split 0 (.dual false 4 [(.onset 24, 2), (.closure [21, 24], 2), (.closure [1, 1], 1), (.box 24, 4), (.pair 22 23, 4), (.strip 21, 1), (.strip 1, 1), (.sparseHalf 0, 4)]) (.dual false 20 [(.denseHalf 0, 8), (.zero [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], 1), (.zero [22, 22, 22, 22, 23, 23, 23, 23], 3), (.zero [21, 21, 22, 22, 22, 22], 2), (.zero [21, 21, 21, 21, 23, 23], 4), (.zero [1, 1, 1, 1, 1], 4)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 25, part 1, pass the exact check. -/
theorem checked25_1 : entries25_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
