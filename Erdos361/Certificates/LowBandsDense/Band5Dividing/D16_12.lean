module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_12 : List Entry := [
  ((16, 14, 16929), .dual false 8 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.shifted [5, 5, 5, 5]), 2), (.ordinary (.strip 9), 2), (.ordinary (.box 5), 8), (.span 0 4 0 4 1, 8), (.span 14 8 2 11 4, 2)]),
  ((16, 14, 17025), .dual false 24 [(.ordinary (.shifted [9, 9, 9, 9]), 4), (.ordinary (.closure [7, 14]), 12), (.ordinary (.onset 0), 12), (.ordinary (.box 14), 12), (.ordinary (.box 9), 8), (.ordinary (.strip 9), 4), (.ordinary (.strip 7), 6), (.ordinary (.strip 0), 6), (.span 14 8 2 11 4, 3)]),
  ((16, 14, 17027), .dual false 8 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.shifted [1, 7, 14, 14]), 4), (.ordinary (.onset 0), 2), (.ordinary (.box 14), 8), (.ordinary (.strip 9), 2), (.ordinary (.strip 7), 2), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 14, 17057), .dual false 24 [(.ordinary (.shifted [9, 9, 9, 9]), 3), (.ordinary (.closure [7, 7]), 6), (.ordinary (.shifted [5, 5, 14, 14, 14]), 2), (.ordinary (.shifted [5, 5, 5, 5]), 5), (.ordinary (.onset 0), 4), (.ordinary (.strip 9), 6), (.ordinary (.strip 7), 6), (.ordinary (.box 5), 24), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 14 8 2 11 4, 6)]),
  ((16, 14, 24577), .dual false 4 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.box 13), 4), (.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 14, 24579), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 2), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.box 13), 8), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 8), (.span 14 8 2 11 4, 2)]),
  ((16, 14, 24609), .dual false 4 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.box 13), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 14, 49153), .dual false 1 [(.ordinary (.pair 14 15), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 14, 49155), .dual false 24 [(.ordinary (.closure [14, 15]), 12), (.ordinary (.shifted [1, 1, 1, 1]), 4), (.ordinary (.onset 0), 12), (.ordinary (.strip 15), 6), (.ordinary (.box 14), 12), (.ordinary (.box 1), 8), (.ordinary (.strip 1), 4), (.ordinary (.strip 0), 6), (.span 14 8 2 11 4, 3)]),
  ((16, 14, 49665), .dual false 4 [(.ordinary (.shifted [9, 14, 14, 15]), 2), (.ordinary (.strip 15), 1), (.ordinary (.box 14), 4), (.ordinary (.strip 9), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 14, 49667), .dual false 8 [(.ordinary (.shifted [9, 14, 14, 15]), 4), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 15), 2), (.ordinary (.box 14), 8), (.ordinary (.strip 9), 2), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 14, 57345), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 2), (.ordinary (.box 13), 8), (.span 0 4 0 4 1, 8), (.span 14 8 2 11 4, 2), (.span 15 16 4 43 8, 1)]),
  ((16, 14, 57347), .dual false 24 [(.ordinary (.closure [15, 15]), 6), (.ordinary (.shifted [13, 13, 14, 14, 14]), 2), (.ordinary (.shifted [13, 13, 13, 13]), 5), (.ordinary (.shifted [1, 1, 1, 1]), 3), (.ordinary (.onset 0), 4), (.ordinary (.strip 15), 6), (.ordinary (.box 13), 24), (.ordinary (.strip 1), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 14 8 2 11 4, 6)]),
  ((16, 15, 32769), .dual false 2 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.box 15), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 15, 32801), .dual false 3 [(.ordinary (.shifted [5, 15, 15, 15]), 1), (.ordinary (.closure [5, 5]), 1), (.ordinary (.box 15), 3), (.ordinary (.box 5), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 15, 32897), .dual false 6 [(.ordinary (.shifted [7, 15, 15, 15, 15, 15]), 1), (.ordinary (.shifted [7, 7, 7, 7, 7, 15]), 1), (.ordinary (.box 15), 6), (.ordinary (.box 7), 6), (.span 0 4 0 4 1, 6)]),
  ((16, 15, 32929), .dual false 12 [(.ordinary (.shifted [5, 15, 15, 15]), 2), (.ordinary (.shifted [5, 7, 7, 15]), 6), (.ordinary (.box 15), 12), (.ordinary (.box 7), 12), (.ordinary (.strip 5), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 15, 33025), .dual false 4 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.closure [8, 15]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 0), 1)]),
  ((16, 15, 33793), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [10, 10, 15, 15]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 15), 2), (.ordinary (.box 10), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 15, 33825), .dual false 12 [(.ordinary (.shifted [5, 15, 15, 15]), 4), (.ordinary (.box 15), 12), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 12), (.span 5 16 4 43 8, 1), (.span 10 8 2 11 4, 3)]),
  ((16, 15, 33921), .dual false 2 [(.ordinary (.shifted [10, 10, 15, 15]), 1), (.ordinary (.shifted [7, 7, 10, 10]), 1), (.ordinary (.box 15), 2), (.ordinary (.box 10), 4), (.ordinary (.box 7), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 15, 33953), .dual false 4 [(.ordinary (.shifted [10, 10, 15, 15]), 1), (.ordinary (.shifted [5, 7, 7, 15]), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 10), 1), (.ordinary (.box 7), 4), (.ordinary (.strip 5), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 34817), .dual false 4 [(.ordinary (.shifted [11, 11, 15, 15, 15, 15]), 1), (.ordinary (.box 15), 4), (.ordinary (.strip 11), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 34849), .dual false 12 [(.ordinary (.shifted [11, 11, 11, 11, 11, 11]), 1), (.ordinary (.shifted [5, 15, 15, 15]), 4), (.ordinary (.closure [5, 5]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 12), (.ordinary (.strip 11), 3), (.ordinary (.strip 5), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_12 : entries16_12.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
