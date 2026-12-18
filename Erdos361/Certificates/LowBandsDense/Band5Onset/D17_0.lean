module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 17, part 0. -/
def entries17_0 : List Entry := [
  ((17, 1, 0, 18441), some (.split 0 (.dual false 6 [(.shifted [3, 3, 3, 3, 3, 3], 1), (.pair 11 14, 6), (.box 3, 6), (.sparseHalf 0, 6)]) (.dual false 330 [(.upper (.mass 0), 40), (.zero [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], 24), (.zero [11, 11, 11, 11, 11, 14], 66), (.zero [3, 3, 3, 3, 3, 3], 55)]))),
  ((17, 1, 0, 4369), some (.dual false 32 [(.closure [8, 8], 8), (.shifted [4, 12, 12, 12, 12], 4), (.closure [4, 4, 4, 4], 7), (.onset 0, 32), (.strip 12, 8), (.strip 8, 8), (.box 4, 32), (.box 0, 32)])),
  ((17, 1, 0, 12561), some (.split 4 (.dual false 364 [(.shifted [13, 13, 13, 13], 16), (.shifted [8, 8, 12, 12, 12], 56), (.shifted [8, 8, 8, 8, 8, 12], 14), (.onset 0, 128), (.strip 13, 32), (.strip 12, 91), (.strip 8, 91), (.box 0, 128), (.pair 0 13, 236), (.sparseHalf 4, 364)]) (.dual true 5 [(.denseHalf 4, 4), (.dense 4 [4, 4, 4, 4, 12, 12, 12], 1)]))),
  ((17, 1, 0, 78097), some (.dual false 12 [(.shifted [13, 13, 13, 13], 2), (.shifted [8, 12, 16, 16], 6), (.box 16, 12), (.box 13, 4), (.strip 13, 2), (.strip 12, 3), (.strip 8, 3), (.pair 0 4, 12)])),
  ((17, 1, 0, 74001), some (.dual false 168 [(.shifted [13, 13, 13, 13], 21), (.shifted [4, 16, 16, 16], 34), (.shifted [4, 8, 8, 8, 8, 8, 8], 14), (.onset 0, 48), (.box 16, 36), (.strip 16, 33), (.strip 13, 42), (.strip 8, 42), (.box 4, 48), (.box 0, 48), (.pair 0 4, 120)])),
  ((17, 1, 0, 67617), some (.split 0 (.dual false 32 [(.onset 11, 4), (.closure [11, 11, 11, 11], 7), (.shifted [5, 16, 16, 16, 16], 4), (.closure [5, 5], 14), (.strip 16, 8), (.box 11, 32), (.box 5, 32), (.sparseHalf 0, 32)]) (.dual false 18 [(.zero [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], 1), (.zero [5, 16, 16, 16, 16], 6), (.zero [5, 5, 5, 5, 5, 5, 11, 11], 2)]))),
  ((17, 1, 0, 98689), some (.dual false 180 [(.closure [8, 16], 16), (.closure [8, 8], 4), (.shifted [7, 15, 15, 15], 30), (.onset 0, 28), (.strip 16, 6), (.strip 15, 45), (.box 8, 24), (.pair 8 16, 156), (.strip 7, 7), (.box 0, 28), (.pair 0 7, 152)])),
  ((17, 1, 0, 65921), some (.split 0 (.dual false 16 [(.closure [16, 16], 8), (.onset 8, 4), (.closure [8, 8, 8, 8], 1), (.closure [7, 8], 8), (.box 16, 16), (.box 8, 16), (.strip 7, 4), (.sparseHalf 0, 16)]) (.dual false 30 [(.zero [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], 2), (.zero [7, 7, 7, 16, 16, 16], 10), (.zero [7, 7, 7, 7, 7], 3)]))),
  ((17, 1, 0, 98561), some (.split 0 (.dual false 12 [(.closure [8, 16], 5), (.shifted [8, 16, 16, 16, 16, 16, 16, 16], 1), (.shifted [8, 8, 8, 15, 15, 15], 2), (.box 16, 12), (.strip 15, 3), (.box 8, 12), (.sparseHalf 0, 12)]) (.dual false 28 [(.closure [15, 15], 1), (.onset 0, 1), (.strip 15, 1), (.box 0, 1), (.upper (.mass 0), 3), (.zero [8, 16, 16, 16, 16, 16, 16, 16], 4), (.zero [8, 8, 8, 15, 15, 15], 8)]))),
  ((17, 1, 0, 122881), some (.split 16 (.dual false 112 [(.shifted [14, 14, 14, 14, 15, 15], 14), (.shifted [13, 13, 15, 15, 15, 15], 5), (.shifted [13, 13, 13, 15, 15], 4), (.onset 0, 44), (.strip 15, 28), (.strip 14, 28), (.strip 13, 11), (.box 0, 44), (.pair 0 13, 68), (.sparseHalf 16, 112)]) (.dual true 5 [(.denseHalf 16, 4), (.dense 16 [13, 13, 13, 16, 16, 16, 16], 1)]))),
  ((17, 1, 0, 114689), some (.split 0 (.dual false 2 [(.closure [15, 15], 1), (.box 15, 2), (.pair 14 16, 2), (.sparseHalf 0, 2)]) (.dual false 200 [(.upper (.mass 0), 50), (.zero [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 11), (.zero [14, 14, 15, 15, 15, 15, 15], 40), (.zero [14, 14, 14, 14, 14, 16], 24)]))),
  ((17, 1, 3, 18441), some (.split 0 (.dual false 4 [(.shifted [3, 3, 3, 3], 1), (.pair 11 14, 4), (.box 3, 4), (.sparseHalf 0, 4)]) (.dual false 66 [(.upper (.mass 0), 8), (.zero [11, 11, 11, 14, 14, 14, 14, 14], 12), (.zero [11, 11, 11, 11, 11, 14], 6), (.zero [3, 3, 3, 3, 3, 3], 11)]))),
  ((17, 1, 4, 4369), some (.dual false 132 [(.shifted [8, 12, 12, 12], 22), (.shifted [4, 4, 4, 8, 8, 8, 8], 11), (.shifted [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 9), (.onset 0, 132), (.strip 12, 33), (.strip 8, 33), (.box 4, 132), (.box 0, 132)])),
  ((17, 1, 4, 12561), some (.dual false 204 [(.shifted [8, 12, 12, 12], 70), (.shifted [8, 8, 8, 8, 12], 8), (.closure [4, 4, 4], 68), (.box 12, 96), (.strip 12, 27), (.strip 8, 51), (.box 4, 204), (.pair 0 13, 204)])),
  ((17, 1, 8, 98689), some (.dual false 36 [(.closure [8, 16], 1), (.shifted [8, 15, 15, 15], 11), (.shifted [7, 16, 16, 16, 16, 16], 1), (.strip 16, 3), (.strip 15, 9), (.box 8, 12), (.pair 8 16, 24), (.pair 0 7, 36)])),
  ((17, 1, 8, 65921), some (.split 0 (.dual false 160 [(.closure [8, 8, 8, 8], 37), (.shifted [7, 16, 16, 16, 16, 16], 32), (.shifted [7, 7, 7, 7, 8], 12), (.box 16, 160), (.box 8, 160), (.strip 7, 40), (.sparseHalf 0, 160)]) (.dual false 30 [(.zero [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], 2), (.zero [7, 7, 7, 16, 16, 16], 10), (.zero [7, 7, 7, 7, 7], 3)]))),
  ((17, 1, 8, 98561), some (.dual false 60 [(.closure [8, 16], 48), (.shifted [8, 16, 16, 16, 16, 16, 16], 2), (.shifted [8, 15, 15, 15], 10), (.onset 0, 60), (.box 16, 60), (.strip 15, 15), (.box 8, 60), (.box 0, 60)])),
  ((17, 1, 15, 32789), some (.split 0 (.dual false 36 [(.shifted [15, 15, 15, 15, 15, 15], 6), (.onset 2, 3), (.closure [2, 4], 18), (.closure [2, 2, 2], 5), (.box 15, 36), (.strip 4, 9), (.box 2, 36), (.sparseHalf 0, 36)]) (.dual false 48 [(.zero [15, 15, 15, 15, 15, 15, 15, 15], 6), (.zero [2, 4, 4, 4, 4], 13), (.zero [2, 2, 2, 2, 2, 2, 2, 4], 5)]))),
  ((17, 1, 15, 114689), some (.split 0 (.dual false 12 [(.shifted [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 1), (.shifted [15, 15, 15, 15, 15, 15], 2), (.shifted [14, 14, 14, 14], 3), (.box 16, 12), (.box 15, 12), (.box 14, 12), (.sparseHalf 0, 12)]) (.dual false 200 [(.upper (.mass 0), 50), (.zero [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 11), (.zero [14, 14, 15, 15, 15, 15, 15], 40), (.zero [14, 14, 14, 14, 14, 16], 24)]))),
  ((17, 1, 16, 65921), some (.split 0 (.dual false 132 [(.shifted [8, 16, 16, 16, 16, 16], 22), (.shifted [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], 10), (.shifted [7, 7, 7, 16], 22), (.box 16, 132), (.box 8, 132), (.strip 7, 33), (.sparseHalf 0, 132)]) (.dual false 30 [(.zero [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], 2), (.zero [7, 7, 7, 16, 16, 16], 10), (.zero [7, 7, 7, 7, 7], 3)]))),
  ((17, 1, 16, 98561), some (.dual false 4 [(.shifted [8, 15, 15, 16], 4), (.onset 0, 4), (.box 16, 4), (.strip 15, 1), (.box 8, 4), (.box 0, 4)])),
  ((17, 1, 16, 122881), some (.split 16 (.dual false 400 [(.shifted [14, 14, 14, 14, 15], 50), (.shifted [13, 15, 15, 15, 15, 15], 27), (.shifted [13, 13, 13, 15], 15), (.onset 0, 144), (.strip 15, 100), (.strip 14, 100), (.strip 13, 36), (.box 0, 144), (.pair 0 13, 256), (.sparseHalf 16, 400)]) (.dual true 5 [(.denseHalf 16, 4), (.dense 16 [13, 13, 13, 16, 16, 16, 16], 1)]))),
  ((17, 1, 16, 114689), some (.split 0 (.dual false 2 [(.closure [15, 15], 1), (.closure [14, 16], 2), (.box 16, 2), (.box 15, 2), (.box 14, 2), (.sparseHalf 0, 2)]) (.dual false 200 [(.upper (.mass 0), 50), (.zero [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], 11), (.zero [14, 14, 15, 15, 15, 15, 15], 40), (.zero [14, 14, 14, 14, 14, 16], 24)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 17, part 0, pass the exact check. -/
theorem checked17_0 : entries17_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
