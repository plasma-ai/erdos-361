module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 19, part 1. -/
def entries19_1 : List Entry := [
  ((19, 1, 16, 66121), some (.dual false 8 [(.shifted [16, 16, 16, 16], 2), (.closure [6, 6], 2), (.closure [3, 9], 4), (.closure [3, 3, 3, 3], 1), (.onset 0, 8), (.box 16, 8), (.strip 9, 2), (.strip 6, 2), (.box 3, 8), (.box 0, 8)])),
  ((19, 1, 17, 491521), some (.split 0 (.dual false 528 [(.shifted [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], 29), (.shifted [17, 17, 17, 17, 17, 17, 18, 18], 61), (.shifted [16, 16, 16, 16, 17], 66), (.shifted [15, 15, 15, 17], 96), (.box 18, 528), (.box 17, 528), (.strip 16, 132), (.box 15, 48), (.strip 15, 120), (.sparseHalf 0, 528)]) (.dual false 96 [(.closure [18, 18], 12), (.onset 18, 12), (.shifted [16, 16, 16, 16, 17], 12), (.box 18, 36), (.strip 16, 24), (.zero [15, 17, 17, 17, 17, 17, 17, 17], 13), (.zero [15, 15, 15, 15, 18, 18], 30), (.zero [15, 15, 15, 15, 17], 5)]))),
  ((19, 1, 18, 262913), some (.split 0 (.dual false 16 [(.closure [18, 18], 8), (.closure [9, 9, 9, 9], 3), (.shifted [8, 8, 8, 8, 9], 4), (.box 18, 16), (.box 9, 16), (.box 8, 16), (.sparseHalf 0, 16)]) (.dual false 595 [(.upper (.mass 0), 175), (.zero [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], 23), (.zero [8, 18, 18, 18, 18, 18, 18, 18], 85), (.zero [8, 8, 8, 8, 8, 9, 9], 102)]))),
  ((19, 1, 18, 395009), some (.dual false 264 [(.shifted [10, 10, 10, 10, 10, 10], 22), (.shifted [9, 17, 17, 17], 4), (.shifted [8, 18, 18, 18, 18, 18], 33), (.shifted [8, 17, 17, 18], 99), (.onset 0, 2), (.box 18, 264), (.box 17, 156), (.strip 17, 27), (.strip 10, 66), (.box 9, 4), (.strip 8, 66), (.pair 0 9, 260), (.strip 0, 1)])),
  ((19, 1, 18, 393985), some (.dual false 20 [(.shifted [9, 17, 17, 17], 20), (.shifted [8, 18, 18, 18, 18, 18], 4), (.shifted [8, 8, 8, 17], 2), (.onset 0, 20), (.box 18, 20), (.box 17, 62), (.box 9, 20), (.strip 8, 5), (.box 0, 20)])),
  ((19, 1, 18, 491521), some (.split 0 (.dual false 300 [(.onset 18, 30), (.shifted [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], 16), (.shifted [16, 16, 17, 17, 17, 17, 17], 40), (.shifted [16, 16, 16, 16, 16, 18], 14), (.shifted [15, 15, 15, 17, 17], 50), (.box 18, 300), (.box 17, 300), (.strip 16, 75), (.strip 15, 75), (.sparseHalf 0, 300)]) (.dual false 2240 [(.onset 18, 336), (.shifted [16, 16, 16, 16, 16, 18], 224), (.box 18, 560), (.strip 16, 560), (.zero [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], 5), (.zero [15, 17, 17, 17, 17, 17, 17, 17], 320), (.zero [15, 15, 15, 15, 18, 18], 795)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 19, part 1, pass the exact check. -/
theorem checked19_1 : entries19_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
