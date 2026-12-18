module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 26, part 0. -/
def entries26_0 : List Entry := [
  ((26, 2, 0, 17436833), some (.split 19 (.dual false 56 [(.closure [12, 24], 28), (.shifted [12, 17, 17, 17, 17], 7), (.closure [12, 12, 12], 7), (.shifted [7, 7, 7, 7], 3), (.closure [5, 5], 28), (.onset 0, 24), (.strip 24, 14), (.strip 17, 14), (.box 12, 56), (.strip 7, 6), (.box 5, 56), (.box 0, 24), (.pair 0 7, 32), (.sparseHalf 19, 56)]) (.dual true 3 [(.denseHalf 19, 2), (.dense 19 [17, 17, 17, 17, 19, 19], 1)]))),
  ((26, 2, 0, 17436705), some (.dual false 12 [(.closure [19, 19, 19, 19, 19, 19], 1), (.closure [17, 19], 6), (.closure [12, 24], 6), (.closure [12, 12, 12], 2), (.closure [5, 5], 6), (.onset 0, 6), (.strip 24, 3), (.box 19, 12), (.strip 17, 3), (.box 12, 12), (.box 5, 12), (.box 0, 6), (.upper (.mass 0), 6)])),
  ((26, 2, 0, 35141761), some (.dual false 24 [(.shifted [20, 20, 20, 20], 3), (.shifted [11, 19, 25, 25], 8), (.shifted [11, 12, 12, 19], 6), (.shifted [7, 7, 7, 7], 3), (.box 25, 8), (.strip 25, 4), (.strip 20, 6), (.box 19, 4), (.strip 19, 5), (.strip 12, 6), (.box 11, 4), (.strip 11, 5), (.strip 7, 6), (.coarse 13 0, 6)])),
  ((26, 2, 2, 57375), some (.dual false 4 [(.shifted [3, 4, 4, 13], 2), (.shifted [2, 4, 4, 14], 2), (.shifted [2, 3, 4, 15], 2), (.shifted [1, 4, 4, 15], 2), (.box 15, 4), (.strip 14, 1), (.strip 13, 1), (.strip 4, 3), (.strip 3, 2), (.box 2, 4), (.strip 1, 1), (.half 0, 4)])),
  ((26, 2, 2, 188431), some (.dual false 4 [(.shifted [3, 15, 15, 17], 1), (.shifted [3, 13, 17, 17], 2), (.shifted [2, 14, 17, 17], 2), (.shifted [2, 2, 3, 17], 1), (.shifted [1, 15, 17, 17], 2), (.strip 17, 1), (.box 15, 4), (.strip 14, 1), (.strip 13, 1), (.box 3, 4), (.box 2, 4), (.strip 1, 1), (.half 0, 4)])),
  ((26, 2, 9, 6431497), some (.dual false 4 [(.shifted [9, 9, 22, 22], 2), (.shifted [3, 17, 21, 21], 1), (.shifted [3, 8, 8, 17], 1), (.shifted [3, 3, 13, 17], 2), (.box 22, 4), (.strip 21, 1), (.strip 17, 2), (.strip 13, 1), (.box 9, 4), (.strip 8, 1), (.strip 3, 1), (.half 0, 4)])),
  ((26, 2, 13, 35141761), some (.dual false 24 [(.shifted [20, 20, 20, 20], 3), (.shifted [11, 19, 25, 25], 8), (.shifted [11, 12, 12, 19], 6), (.shifted [7, 7, 7, 7], 3), (.box 25, 8), (.strip 25, 4), (.strip 20, 6), (.box 19, 4), (.strip 19, 5), (.strip 12, 6), (.box 11, 4), (.strip 11, 5), (.strip 7, 6), (.coarse 13 0, 6)])),
  ((26, 2, 15, 57375), some (.dual false 4 [(.shifted [3, 4, 4, 13], 2), (.shifted [2, 4, 4, 14], 2), (.shifted [2, 3, 4, 15], 2), (.shifted [1, 4, 4, 15], 2), (.box 15, 4), (.strip 14, 1), (.strip 13, 1), (.strip 4, 3), (.strip 3, 2), (.box 2, 4), (.strip 1, 1), (.half 0, 4)])),
  ((26, 2, 15, 188431), some (.dual false 4 [(.shifted [3, 15, 15, 17], 1), (.shifted [3, 13, 17, 17], 2), (.shifted [2, 14, 17, 17], 2), (.shifted [2, 2, 3, 17], 1), (.shifted [1, 15, 17, 17], 2), (.strip 17, 1), (.box 15, 4), (.strip 14, 1), (.strip 13, 1), (.box 3, 4), (.box 2, 4), (.strip 1, 1), (.half 0, 4)])),
  ((26, 2, 19, 17436833), some (.split 0 (.dual false 2280 [(.shifted [24, 24, 24, 24, 24], 76), (.onset 19, 340), (.shifted [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], 59), (.shifted [17, 17, 17, 17], 285), (.shifted [12, 12, 12, 12, 12, 12, 24, 24], 380), (.shifted [7, 7, 7, 7, 7, 7], 190), (.shifted [5, 5, 5, 5, 5, 5, 19, 19], 380), (.strip 24, 570), (.box 19, 2280), (.strip 17, 570), (.box 12, 2280), (.strip 7, 570), (.box 5, 2280), (.sparseHalf 0, 2280)]) (.dual true 3 [(.denseHalf 0, 2), (.zero [7, 7, 7, 7], 1)]))),
  ((26, 2, 19, 17436705), some (.dual false 4 [(.closure [19, 24], 1), (.closure [17, 19], 3), (.closure [12, 24], 1), (.closure [12, 12, 12], 1), (.closure [5, 5], 2), (.onset 0, 2), (.strip 24, 1), (.box 19, 4), (.strip 17, 1), (.box 12, 4), (.box 5, 4), (.box 0, 2), (.upper (.mass 0), 2)])),
  ((26, 2, 22, 6431497), some (.dual false 4 [(.shifted [9, 9, 22, 22], 2), (.shifted [3, 17, 21, 21], 1), (.shifted [3, 8, 8, 17], 1), (.shifted [3, 3, 13, 17], 2), (.box 22, 4), (.strip 21, 1), (.strip 17, 2), (.strip 13, 1), (.box 9, 4), (.strip 8, 1), (.strip 3, 1), (.half 0, 4)])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 26, part 0, pass the exact check. -/
theorem checked26_0 : entries26_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
