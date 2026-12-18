module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 22, part 0. -/
def entries22_0 : List Entry := [
  ((22, 2, 0, 3148417), some (.dual false 4 [(.shifted [7, 20, 20, 21], 1), (.shifted [7, 9, 9, 21], 1), (.strip 21, 1), (.strip 20, 1), (.strip 9, 1), (.strip 7, 1), (.coarse 11 0, 1)])),
  ((22, 2, 0, 3673601), some (.dual false 4 [(.shifted [10, 19, 19, 20], 2), (.shifted [9, 19, 19, 21], 2), (.strip 21, 1), (.strip 20, 1), (.strip 19, 1), (.strip 10, 1), (.strip 9, 1), (.coarse 11 0, 1)])),
  ((22, 2, 0, 4063233), some (.split 20 (.split 21 (.dual false 280 [(.shifted [18, 18, 19, 19, 19, 19], 35), (.shifted [18, 18, 18, 18, 18], 14), (.shifted [17, 17, 17, 17], 13), (.onset 0, 104), (.strip 19, 70), (.strip 18, 70), (.strip 17, 26), (.box 0, 104), (.pair 0 17, 176), (.sparseHalf 20, 280), (.sparseHalf 21, 280)]) (.dual false 48 [(.closure [19, 19], 2), (.shifted [18, 18, 19, 19, 19, 19], 5), (.onset 0, 12), (.strip 19, 12), (.strip 18, 5), (.box 0, 12), (.pair 0 17, 36), (.sparseHalf 20, 48), (.dense 21 [18, 18, 18, 18, 21, 21, 21, 21], 7), (.dense 21 [17, 17, 17, 21, 21, 21, 21, 21], 4)])) (.dual true 6 [(.denseHalf 20, 5), (.dense 20 [17, 17, 20, 20, 20, 20, 20], 1)]))),
  ((22, 2, 0, 3932161), some (.split 0 (.dual false 20 [(.onset 21, 5), (.closure [21, 21, 21, 21, 21], 1), (.closure [19, 20], 20), (.closure [18, 21], 10), (.box 21, 20), (.box 20, 20), (.box 19, 20), (.strip 18, 5), (.sparseHalf 0, 20)]) (.dual false 20 [(.zero [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], 1), (.zero [19, 19, 19, 19, 20, 20, 20, 20], 3), (.zero [18, 18, 19, 19, 19, 19], 2), (.zero [18, 18, 18, 18, 20, 20], 4)]))),
  ((22, 2, 2, 14351), some (.dual false 8 [(.shifted [3, 3, 3, 11], 4), (.shifted [2, 3, 3, 12], 4), (.shifted [1, 3, 3, 13], 4), (.box 13, 4), (.strip 12, 2), (.strip 11, 2), (.strip 3, 2), (.box 2, 4), (.coarseAbsent 11 2, 1), (.strip 1, 2), (.half 0, 8)])),
  ((22, 2, 11, 3148417), some (.dual false 4 [(.shifted [7, 20, 20, 21], 1), (.shifted [7, 9, 9, 21], 1), (.strip 21, 1), (.strip 20, 1), (.strip 9, 1), (.strip 7, 1), (.coarse 11 0, 1)])),
  ((22, 2, 11, 3673601), some (.dual false 4 [(.shifted [10, 19, 19, 20], 2), (.shifted [9, 19, 19, 21], 2), (.strip 21, 1), (.strip 20, 1), (.strip 19, 1), (.strip 10, 1), (.strip 9, 1), (.coarse 11 0, 1)])),
  ((22, 2, 13, 14351), some (.dual false 8 [(.shifted [3, 3, 3, 11], 4), (.shifted [2, 3, 3, 12], 4), (.shifted [1, 3, 3, 13], 4), (.box 13, 4), (.strip 12, 2), (.strip 11, 2), (.strip 3, 2), (.box 2, 4), (.coarseAbsent 11 2, 1), (.strip 1, 2), (.half 0, 8)])),
  ((22, 2, 20, 4063233), some (.dual false 12 [(.closure [20, 20], 2), (.shifted [17, 17, 19, 19], 3), (.shifted [17, 17, 18, 20], 8), (.shifted [17, 17, 17, 21], 12), (.box 21, 12), (.box 20, 12), (.strip 19, 3), (.strip 18, 3), (.strip 17, 3), (.upper (.mass 0), 12)])),
  ((22, 2, 20, 3932161), some (.split 0 (.dual false 300 [(.shifted [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], 16), (.shifted [19, 19, 20, 20, 20, 20, 20], 40), (.shifted [19, 19, 19, 19, 19, 21], 44), (.shifted [18, 18, 18, 20, 20], 50), (.box 21, 300), (.box 20, 300), (.box 19, 300), (.strip 18, 75), (.sparseHalf 0, 300)]) (.dual false 20 [(.zero [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], 1), (.zero [19, 19, 19, 19, 20, 20, 20, 20], 3), (.zero [18, 18, 19, 19, 19, 19], 2), (.zero [18, 18, 18, 18, 20, 20], 4)]))),
  ((22, 2, 21, 4063233), some (.split 20 (.dual false 512 [(.closure [21, 21, 21, 21, 21], 51), (.shifted [19, 19, 19, 19, 19, 21, 21, 21], 43), (.shifted [18, 18, 18, 18, 21, 21], 64), (.shifted [17, 17, 17, 19], 41), (.onset 0, 144), (.box 21, 512), (.strip 19, 128), (.strip 18, 128), (.strip 17, 36), (.box 0, 144), (.pair 0 17, 368), (.sparseHalf 20, 512)]) (.dual true 6 [(.denseHalf 20, 5), (.dense 20 [17, 17, 20, 20, 20, 20, 20], 1)]))),
  ((22, 2, 21, 3932161), some (.split 0 (.dual false 20 [(.onset 21, 5), (.closure [21, 21, 21, 21, 21], 1), (.closure [18, 21], 10), (.box 21, 20), (.pair 19 20, 20), (.strip 18, 5), (.sparseHalf 0, 20)]) (.dual false 20 [(.zero [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], 1), (.zero [19, 19, 19, 19, 20, 20, 20, 20], 3), (.zero [18, 18, 19, 19, 19, 19], 2), (.zero [18, 18, 18, 18, 20, 20], 4)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 22, part 0, pass the exact check. -/
theorem checked22_0 : entries22_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
