module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 37, part 5. -/
def entries37_5 : List Entry := [
  ((37, 1, 36, 137170518017), some (.split 35 (.dual false 20 [(.closure [33, 34], 6), (.closure [32, 32], 5), (.closure [31, 33], 10), (.closure [30, 34], 14), (.shifted [28, 28, 33, 33, 33, 33], 1), (.shifted [28, 28, 28, 30], 2), (.onset 0, 16), (.box 34, 20), (.box 33, 20), (.strip 32, 5), (.strip 31, 5), (.strip 30, 5), (.pair 29 36, 20), (.strip 28, 4), (.box 0, 16), (.pair 0 28, 4), (.sparseHalf 35, 20)]) (.dual true 3 [(.denseHalf 35, 2), (.dense 35 [29, 29, 29, 29, 35, 35], 1)]))),
  ((37, 1, 36, 136902082561), some (.split 0 (.dual false 60 [(.onset 36, 42), (.closure [34, 35, 35, 35], 9), (.closure [34, 34, 34], 7), (.closure [31, 34], 30), (.closure [30, 35], 30), (.closure [29, 36], 18), (.shifted [29, 29, 29, 29, 35], 3), (.box 36, 60), (.box 35, 60), (.box 34, 60), (.pair 32 33, 60), (.strip 31, 15), (.strip 30, 15), (.strip 29, 15), (.sparseHalf 0, 60)]) (.dual false 252 [(.onset 36, 126), (.closure [31, 35, 36], 90), (.closure [31, 34], 36), (.closure [30, 35], 126), (.box 36, 216), (.box 35, 216), (.box 34, 36), (.strip 31, 63), (.strip 30, 63), (.denseHalf 0, 28), (.zero [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35], 2), (.zero [32, 32, 32, 32, 32, 32, 32, 36], 36), (.zero [29, 33, 33, 33, 33, 33, 33, 33], 34), (.zero [29, 29, 29, 34, 34, 34, 34], 54), (.zero [29, 29, 29, 29, 33], 14)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 37, part 5, pass the exact check. -/
theorem checked37_5 : entries37_5.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
