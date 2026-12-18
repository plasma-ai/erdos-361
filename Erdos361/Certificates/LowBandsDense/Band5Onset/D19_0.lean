module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 19, part 0. -/
def entries19_0 : List Entry := [
  ((19, 1, 0, 163861), some (.split 0 (.dual false 1620 [(.shifted [15, 17, 17, 17, 17, 17, 17, 17], 210), (.shifted [15, 15, 15, 15, 17], 150), (.shifted [4, 4, 4, 4, 4], 162), (.onset 2, 140), (.shifted [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 148), (.box 17, 1620), (.strip 15, 405), (.strip 4, 405), (.box 2, 1620), (.sparseHalf 0, 1620)]) (.dual false 90 [(.denseHalf 0, 24), (.zero [15, 17, 17, 17, 17, 17, 17, 17], 10), (.zero [15, 15, 15, 15, 17], 20), (.zero [4, 4, 4, 4, 4], 18), (.zero [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 9)]))),
  ((19, 1, 0, 66121), some (.split 0 (.dual false 360 [(.shifted [16, 16, 16, 16, 16, 16], 60), (.shifted [6, 6, 6, 6, 6, 9], 3), (.onset 3, 25), (.shifted [3, 3, 3, 6, 6, 6, 6, 6], 33), (.shifted [3, 3, 3, 3, 9, 9, 9], 59), (.box 16, 360), (.strip 9, 90), (.strip 6, 90), (.box 3, 360), (.sparseHalf 0, 360)]) (.dual false 36 [(.onset 3, 6), (.shifted [3, 6, 6, 6, 6, 6, 6], 3), (.strip 6, 9), (.box 3, 9), (.zero [16, 16, 16, 16, 16, 16], 6), (.zero [3, 9, 9, 9, 9], 7), (.zero [3, 3, 3, 3, 9, 9, 9], 5)]))),
  ((19, 1, 0, 16945), some (.split 14 (.dual false 140 [(.closure [9, 9], 70), (.shifted [5, 5, 5, 5], 3), (.shifted [4, 4, 4, 4, 4], 14), (.onset 0, 24), (.box 9, 140), (.strip 5, 6), (.strip 4, 35), (.box 0, 24), (.pair 0 5, 116), (.sparseHalf 14, 140)]) (.dual false 6 [(.closure [9, 9], 3), (.box 9, 6), (.pair 0 5, 6), (.dense 14 [4, 4, 4, 4, 14, 14, 14], 2)]))),
  ((19, 1, 0, 279089), some (.dual false 360 [(.closure [9, 14], 6), (.shifted [14, 14, 14, 18, 18, 18], 2), (.shifted [5, 5, 5, 5], 45), (.shifted [4, 18, 18, 18], 58), (.onset 0, 104), (.strip 18, 90), (.box 14, 12), (.pair 9 14, 348), (.strip 9, 3), (.strip 5, 90), (.strip 4, 26), (.box 0, 104), (.pair 0 4, 256)])),
  ((19, 1, 0, 34961), some (.split 0 (.dual false 160 [(.onset 15, 44), (.closure [15, 15, 15, 15], 29), (.closure [11, 11], 70), (.shifted [7, 7, 7, 7, 11], 20), (.shifted [4, 4, 4, 4, 4], 16), (.box 15, 160), (.box 11, 160), (.strip 7, 40), (.strip 4, 40), (.sparseHalf 0, 160)]) (.dual false 280 [(.denseHalf 0, 72), (.zero [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], 15), (.zero [11, 11, 11, 11, 11, 11, 15, 15], 35), (.zero [7, 7, 7, 7, 11], 70), (.zero [4, 4, 4, 4, 4], 56)]))),
  ((19, 1, 0, 16913), some (.dual false 8 [(.closure [14, 14, 14, 14], 1), (.closure [9, 9], 4), (.closure [4, 14], 4), (.onset 0, 8), (.box 14, 8), (.box 9, 8), (.strip 4, 2), (.box 0, 8)])),
  ((19, 1, 0, 279073), some (.dual false 16 [(.closure [9, 14], 16), (.shifted [5, 18, 18, 18, 18], 2), (.onset 0, 3), (.strip 18, 4), (.box 14, 16), (.box 9, 16), (.strip 5, 1), (.box 0, 3), (.upper (.mass 0), 1), (.pair 0 5, 12)])),
  ((19, 1, 0, 394113), some (.dual false 4 [(.shifted [7, 7, 8, 17], 2), (.shifted [7, 7, 7, 9, 9], 1), (.strip 17, 1), (.strip 9, 1), (.strip 8, 1), (.box 7, 4), (.pair 0 18, 4)])),
  ((19, 1, 0, 459521), some (.dual false 52 [(.shifted [9, 16, 16, 17], 10), (.shifted [8, 16, 17, 17], 8), (.shifted [8, 16, 16, 18], 18), (.onset 0, 4), (.strip 18, 9), (.strip 17, 13), (.box 16, 52), (.strip 9, 5), (.strip 8, 13), (.box 0, 4), (.pair 0 18, 16), (.pair 0 9, 32)])),
  ((19, 1, 0, 393985), some (.split 0 (.dual false 136 [(.onset 9, 17), (.shifted [9, 17, 17, 17, 17], 17), (.shifted [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], 6), (.shifted [8, 18, 18, 18, 18, 18, 18, 18], 18), (.shifted [8, 8, 8, 8, 8, 18], 10), (.box 18, 136), (.strip 17, 34), (.box 9, 136), (.strip 8, 34), (.sparseHalf 0, 136)]) (.dual false 17 [(.denseHalf 0, 27), (.zero [9, 17, 17, 17, 17], 17), (.zero [8, 18, 18, 18, 18, 18, 18, 18], 2), (.zero [8, 8, 8, 8, 8, 18], 3)]))),
  ((19, 1, 0, 262913), some (.split 0 (.dual false 2 [(.closure [18, 18], 1), (.box 18, 2), (.pair 8 9, 2), (.sparseHalf 0, 2)]) (.dual false 595 [(.upper (.mass 0), 175), (.zero [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], 23), (.zero [8, 18, 18, 18, 18, 18, 18, 18], 85), (.zero [8, 8, 8, 8, 8, 9, 9], 102)]))),
  ((19, 1, 0, 393473), some (.dual false 92 [(.closure [17, 18], 22), (.shifted [8, 18, 18, 18, 18, 18, 18, 18], 10), (.shifted [8, 8, 8, 17, 17], 12), (.onset 0, 92), (.box 18, 92), (.strip 17, 23), (.strip 8, 23), (.box 0, 92)])),
  ((19, 1, 0, 147969), some (.dual false 116 [(.shifted [14, 14, 14, 14, 14, 14, 14, 17], 10), (.shifted [9, 17, 17, 17, 17], 12), (.closure [9, 14], 46), (.onset 0, 116), (.strip 17, 29), (.box 14, 116), (.strip 9, 29), (.box 0, 116)])),
  ((19, 1, 0, 279041), some (.dual false 12 [(.shifted [14, 14, 14, 18, 18, 18], 1), (.closure [9, 18], 3), (.onset 0, 12), (.strip 18, 3), (.box 14, 3), (.box 9, 3), (.pair 9 14, 9), (.box 0, 12)])),
  ((19, 1, 0, 393729), some (.dual false 20 [(.closure [17, 18], 2), (.closure [9, 18], 18), (.shifted [9, 17, 17, 17, 17], 2), (.onset 0, 20), (.box 18, 20), (.strip 17, 5), (.box 9, 20), (.box 0, 20)])),
  ((19, 1, 0, 491521), some (.split 0 (.dual false 44 [(.onset 18, 20), (.closure [17, 17, 18], 4), (.closure [16, 17], 22), (.closure [15, 18], 20), (.shifted [15, 17, 17, 17, 17, 17, 17, 17], 2), (.box 18, 44), (.box 17, 44), (.strip 16, 11), (.strip 15, 11), (.sparseHalf 0, 44)]) (.dual false 266 [(.onset 18, 14), (.shifted [16, 16, 16, 16, 16, 16], 7), (.box 18, 14), (.strip 16, 21), (.zero [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], 13), (.zero [16, 16, 16, 16, 16, 18, 18, 18], 6), (.zero [15, 17, 17, 17, 17, 17, 17, 17], 38), (.zero [15, 15, 15, 16, 16], 76)]))),
  ((19, 1, 0, 425985), some (.dual false 20 [(.closure [17, 18], 18), (.closure [15, 18], 2), (.shifted [15, 15, 15, 15, 17], 2), (.onset 0, 20), (.box 18, 20), (.box 17, 20), (.strip 15, 5), (.box 0, 20)])),
  ((19, 1, 1, 3087), some (.dual false 4 [(.shifted [2, 3, 3, 10], 2), (.shifted [1, 3, 3, 11], 2), (.strip 11, 1), (.strip 10, 1), (.strip 3, 1), (.strip 2, 1), (.box 1, 2), (.half 0, 2), (.pair 0 1, 2)])),
  ((19, 1, 2, 527), some (.dual false 28 [(.shifted [2, 2, 3, 9], 14), (.shifted [1, 1, 1, 1, 1, 1, 1, 9], 2), (.onset 0, 10), (.strip 9, 7), (.strip 3, 7), (.box 2, 28), (.strip 1, 7), (.half 0, 8), (.strip 0, 5)])),
  ((19, 1, 2, 163861), some (.split 0 (.dual false 12 [(.closure [17, 17, 17], 2), (.closure [15, 17], 6), (.shifted [4, 4, 4, 4], 1), (.shifted [2, 2, 2, 2, 4, 4], 3), (.box 17, 12), (.strip 15, 3), (.box 4, 8), (.strip 4, 1), (.box 2, 12), (.sparseHalf 0, 12)]) (.dual false 18 [(.shifted [4, 4, 4, 4], 1), (.shifted [2, 2, 2, 2, 2, 2, 2, 2], 1), (.strip 4, 2), (.box 2, 8), (.zero [15, 17, 17, 17, 17, 17, 17, 17], 2), (.zero [15, 15, 15, 15, 17], 4), (.zero [4, 4, 4, 4, 4], 2), (.zero [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 1)]))),
  ((19, 1, 3, 66121), some (.split 0 (.dual false 68 [(.closure [16, 16], 34), (.shifted [6, 9, 9, 9], 24), (.shifted [3, 6, 6, 6, 6, 6], 2), (.closure [3, 3, 3], 22), (.box 16, 68), (.box 9, 32), (.strip 9, 9), (.strip 6, 17), (.box 3, 68), (.sparseHalf 0, 68)]) (.dual false 180 [(.onset 3, 27), (.shifted [3, 6, 6, 6, 6, 6], 18), (.strip 6, 45), (.box 3, 45), (.zero [16, 16, 16, 16, 16, 16], 30), (.zero [3, 9, 9, 9, 9], 35), (.zero [3, 3, 3, 3, 9, 9, 9], 25)]))),
  ((19, 1, 7, 74883), some (.dual false 12 [(.closure [13, 13, 13], 1), (.shifted [1, 7, 7, 10], 3), (.shifted [1, 1, 10, 13], 3), (.shifted [1, 1, 7, 16], 6), (.strip 16, 3), (.strip 13, 3), (.strip 10, 3), (.box 7, 12), (.strip 1, 3), (.half 0, 12)])),
  ((19, 1, 9, 279073), some (.dual false 4 [(.shifted [9, 14, 18, 18], 4), (.strip 18, 1), (.box 14, 4), (.box 9, 4), (.pair 0 5, 4)])),
  ((19, 1, 9, 393985), some (.split 0 (.dual false 276 [(.shifted [9, 9, 9, 17, 17, 17], 73), (.shifted [8, 18, 18, 18, 18, 18, 18], 46), (.closure [8, 9], 57), (.shifted [8, 8, 8, 8, 8], 7), (.box 18, 276), (.box 17, 48), (.strip 17, 57), (.box 9, 276), (.strip 8, 69), (.sparseHalf 0, 276)]) (.dual false 70 [(.onset 9, 9), (.shifted [8, 8, 8, 8, 8], 6), (.box 9, 9), (.strip 8, 15), (.denseHalf 0, 72), (.zero [9, 17, 17, 17, 17], 61), (.zero [8, 18, 18, 18, 18, 18, 18, 18], 10)]))),
  ((19, 1, 9, 262913), some (.split 0 (.dual false 2 [(.closure [18, 18], 1), (.closure [8, 9], 2), (.box 18, 2), (.box 9, 2), (.box 8, 2), (.sparseHalf 0, 2)]) (.dual false 595 [(.upper (.mass 0), 175), (.zero [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], 23), (.zero [8, 18, 18, 18, 18, 18, 18, 18], 85), (.zero [8, 8, 8, 8, 8, 9, 9], 102)]))),
  ((19, 1, 9, 279041), some (.dual false 4 [(.shifted [9, 14, 18, 18], 4), (.onset 0, 4), (.strip 18, 1), (.box 14, 4), (.box 9, 4), (.box 0, 4)])),
  ((19, 1, 9, 393729), some (.dual false 12 [(.closure [17, 18], 3), (.shifted [9, 9, 9, 17, 17, 17], 1), (.onset 0, 12), (.box 18, 3), (.strip 17, 3), (.box 9, 3), (.pair 9 18, 9), (.box 0, 12)])),
  ((19, 1, 12, 4437), some (.dual false 4 [(.shifted [4, 6, 12, 12], 2), (.shifted [2, 8, 12, 12], 2), (.box 12, 4), (.strip 8, 1), (.strip 6, 1), (.strip 4, 1), (.strip 2, 1), (.half 0, 4)])),
  ((19, 1, 14, 16945), some (.dual false 160 [(.closure [14, 14, 14, 14], 37), (.shifted [4, 9, 9, 9, 9, 9], 32), (.shifted [4, 4, 4, 4, 14], 12), (.box 14, 160), (.box 9, 160), (.strip 4, 40), (.pair 0 5, 160)])),
  ((19, 1, 14, 279089), some (.dual false 52 [(.shifted [14, 18, 18, 18], 16), (.shifted [4, 9, 18, 18], 8), (.shifted [4, 4, 4, 18], 6), (.strip 18, 13), (.box 14, 16), (.pair 9 14, 36), (.strip 9, 4), (.strip 4, 13), (.pair 0 5, 52)])),
  ((19, 1, 14, 16913), some (.dual false 32 [(.closure [14, 14, 14, 14], 7), (.closure [9, 9], 16), (.shifted [4, 4, 4, 4, 14], 4), (.onset 0, 32), (.box 14, 32), (.box 9, 32), (.strip 4, 8), (.box 0, 32)])),
  ((19, 1, 15, 35875), some (.dual false 4 [(.shifted [10, 11, 11, 15], 3), (.closure [5, 5], 1), (.shifted [1, 1, 11, 15], 1), (.box 15, 4), (.strip 11, 1), (.strip 10, 1), (.strip 5, 1), (.strip 1, 1), (.half 0, 4)])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 19, part 0, pass the exact check. -/
theorem checked19_0 : entries19_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
