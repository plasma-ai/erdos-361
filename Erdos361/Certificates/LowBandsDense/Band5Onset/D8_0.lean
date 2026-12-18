module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 8, part 0. -/
def entries8_0 : List Entry := [
  ((8, 4, 0, 35), some (.split 0 (.dual false 24 [(.shifted [5, 5, 5, 5], 5), (.shifted [1, 1, 1, 1], 3), (.box 5, 16), (.strip 5, 2), (.strip 1, 6), (.sparseHalf 0, 24)]) (.dual true 3 [(.denseHalf 0, 2), (.zero [5, 5, 5, 5], 1)]))),
  ((8, 4, 0, 131), some (.split 0 (.dual false 24 [(.shifted [7, 7, 7, 7], 5), (.shifted [1, 1, 1, 1], 3), (.box 7, 16), (.strip 7, 2), (.strip 1, 6), (.sparseHalf 0, 24)]) (.dual true 3 [(.denseHalf 0, 2), (.zero [7, 7, 7, 7], 1)]))),
  ((8, 4, 0, 41), some (.split 0 (.dual false 24 [(.shifted [5, 5, 5, 5], 5), (.shifted [3, 3, 3, 3], 3), (.box 5, 16), (.strip 5, 2), (.strip 3, 6), (.sparseHalf 0, 24)]) (.dual true 3 [(.denseHalf 0, 2), (.zero [5, 5, 5, 5], 1)]))),
  ((8, 4, 0, 137), some (.split 0 (.dual false 24 [(.shifted [7, 7, 7, 7], 5), (.shifted [3, 3, 3, 3], 3), (.box 7, 16), (.strip 7, 2), (.strip 3, 6), (.sparseHalf 0, 24)]) (.dual true 3 [(.denseHalf 0, 2), (.zero [7, 7, 7, 7], 1)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 8, part 0, pass the exact check. -/
theorem checked8_0 : entries8_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
