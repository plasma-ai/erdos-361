module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 24, part 0. -/
def entries24_0 : List Entry := [
  ((24, 12, 0, 197507), some (.dual false 288 [(.closure [16, 16], 12), (.shifted [9, 17, 17, 17], 4), (.shifted [7, 7, 7, 7, 8], 36), (.shifted [1, 9, 9, 17], 70), (.shifted [1, 1, 17, 17], 31), (.strip 17, 72), (.box 16, 24), (.strip 9, 72), (.box 8, 24), (.strip 7, 72), (.strip 1, 66), (.pair 0 1, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 8487299), some (.dual false 288 [(.closure [16, 16], 12), (.shifted [15, 23, 23, 23], 4), (.shifted [7, 15, 15, 23], 70), (.shifted [7, 7, 23, 23], 31), (.shifted [1, 1, 1, 1, 8], 36), (.strip 23, 72), (.box 16, 24), (.strip 15, 72), (.box 8, 24), (.strip 7, 66), (.strip 1, 72), (.pair 0 7, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 8585987), some (.dual false 288 [(.shifted [16, 23, 23, 23, 23], 36), (.shifted [9, 17, 17, 17], 4), (.closure [8, 8], 12), (.shifted [1, 9, 9, 17], 70), (.shifted [1, 1, 17, 17], 31), (.strip 23, 72), (.strip 17, 72), (.box 16, 24), (.strip 9, 72), (.box 8, 24), (.strip 1, 66), (.pair 0 1, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 592169), some (.dual false 288 [(.shifted [11, 11, 19, 19], 31), (.closure [8, 8], 12), (.shifted [5, 5, 5, 5, 16], 36), (.shifted [3, 19, 19, 19], 4), (.shifted [3, 3, 11, 19], 70), (.strip 19, 72), (.box 16, 24), (.strip 11, 66), (.box 8, 24), (.strip 5, 72), (.strip 3, 72), (.pair 0 11, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 600329), some (.dual false 288 [(.shifted [13, 13, 13, 13, 16, 16], 12), (.shifted [11, 11, 19, 19], 31), (.shifted [8, 13, 13, 13, 13], 24), (.shifted [3, 11, 11, 11], 4), (.shifted [3, 3, 11, 19], 70), (.strip 19, 66), (.box 16, 24), (.strip 13, 72), (.strip 11, 72), (.box 8, 24), (.strip 3, 72), (.pair 0 19, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 2173217), some (.dual false 288 [(.shifted [13, 13, 13, 21], 4), (.shifted [11, 11, 11, 11, 16], 36), (.closure [8, 8], 12), (.shifted [5, 13, 21, 21], 70), (.shifted [5, 5, 13, 13], 31), (.strip 21, 72), (.box 16, 24), (.strip 13, 72), (.strip 11, 72), (.box 8, 24), (.strip 5, 66), (.pair 0 5, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 2695457), some (.dual false 288 [(.shifted [16, 16, 19, 19, 19, 19], 12), (.shifted [13, 13, 13, 21], 4), (.shifted [8, 19, 19, 19, 19], 24), (.shifted [5, 13, 21, 21], 70), (.shifted [5, 5, 13, 13], 31), (.strip 21, 72), (.strip 19, 72), (.box 16, 24), (.strip 13, 72), (.box 8, 24), (.strip 5, 66), (.pair 0 5, 24), (.coarse 8 0, 66)])),
  ((24, 12, 0, 8618369), some (.dual false 288 [(.shifted [16, 17, 17, 17, 17], 36), (.shifted [15, 23, 23, 23], 4), (.closure [8, 8], 12), (.shifted [7, 15, 15, 23], 70), (.shifted [7, 7, 23, 23], 31), (.strip 23, 72), (.strip 17, 72), (.box 16, 24), (.strip 15, 72), (.box 8, 24), (.strip 7, 66), (.pair 0 7, 24), (.coarse 8 0, 66)])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 24, part 0, pass the exact check. -/
theorem checked24_0 : entries24_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
