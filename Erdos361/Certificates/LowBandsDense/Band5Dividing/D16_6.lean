module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_6 : List Entry := [
  ((16, 7, 4257), .dual false 4 [(.ordinary (.closure [7, 7]), 2), (.ordinary (.shifted [5, 5, 12, 12]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 12), 1), (.ordinary (.box 7), 4), (.ordinary (.strip 5), 1), (.ordinary (.strip 0), 1)]),
  ((16, 7, 4481), .dual false 4 [(.ordinary (.shifted [7, 7, 8, 12]), 2), (.ordinary (.strip 12), 1), (.ordinary (.strip 8), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 8321), .dual false 3 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.shifted [7, 7, 7, 13]), 1), (.ordinary (.box 13), 3), (.ordinary (.box 7), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 7, 8329), .dual false 12 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.shifted [7, 7, 7, 13]), 4), (.ordinary (.shifted [3, 3, 3, 3, 3, 3]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 3), (.ordinary (.box 7), 12), (.ordinary (.strip 3), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 7, 9345), .dual false 12 [(.ordinary (.shifted [7, 7, 7, 13]), 4), (.ordinary (.box 13), 4), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 12), (.span 10 8 2 11 4, 3), (.span 13 16 4 43 8, 1)]),
  ((16, 7, 9353), .dual false 60 [(.ordinary (.closure [13, 13, 13]), 3), (.ordinary (.shifted [7, 7, 7, 13]), 21), (.ordinary (.shifted [3, 3, 3, 3, 3, 3]), 5), (.ordinary (.onset 0), 8), (.ordinary (.strip 13), 15), (.ordinary (.box 7), 60), (.ordinary (.strip 3), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 10 8 2 11 4, 15)]),
  ((16, 7, 12417), .dual false 12 [(.ordinary (.shifted [12, 12, 13, 13]), 3), (.ordinary (.shifted [7, 7, 7, 13]), 4), (.ordinary (.strip 13), 3), (.ordinary (.strip 12), 3), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 7, 16513), .dual false 1 [(.ordinary (.pair 7 14), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 7, 16521), .dual false 12 [(.ordinary (.shifted [3, 3, 14, 14]), 3), (.ordinary (.shifted [3, 3, 7, 7, 7, 7]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 14), 3), (.ordinary (.box 7), 4), (.ordinary (.box 3), 4), (.ordinary (.strip 3), 2), (.ordinary (.pair 0 7), 8), (.ordinary (.strip 0), 1)]),
  ((16, 7, 16545), .dual false 4 [(.ordinary (.pair 5 7), 4), (.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 7, 16553), .dual false 4 [(.ordinary (.shifted [3, 3, 14, 14]), 1), (.ordinary (.shifted [3, 3, 5, 7]), 2), (.ordinary (.strip 14), 1), (.ordinary (.box 7), 2), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 7), 2)]),
  ((16, 7, 16769), .dual false 60 [(.ordinary (.shifted [8, 14, 14, 14]), 10), (.ordinary (.closure [7, 8]), 12), (.ordinary (.shifted [7, 7, 7, 7, 7, 7, 8]), 8), (.ordinary (.onset 0), 24), (.ordinary (.strip 14), 15), (.ordinary (.strip 8), 15), (.ordinary (.box 7), 60), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 7, 20609), .dual false 60 [(.ordinary (.shifted [12, 12, 12, 14]), 12), (.ordinary (.closure [7, 14]), 18), (.ordinary (.closure [7, 7, 7]), 14), (.ordinary (.onset 0), 30), (.ordinary (.strip 14), 15), (.ordinary (.box 12), 12), (.ordinary (.strip 12), 12), (.ordinary (.box 7), 60), (.ordinary (.strip 0), 15)]),
  ((16, 7, 20641), .dual false 88 [(.ordinary (.shifted [12, 14, 14, 14, 14, 14]), 4), (.ordinary (.shifted [12, 12, 14, 14, 14]), 8), (.ordinary (.shifted [5, 5, 12, 12]), 22), (.ordinary (.onset 0), 44), (.ordinary (.strip 14), 22), (.ordinary (.box 12), 40), (.ordinary (.strip 12), 12), (.ordinary (.strip 5), 22), (.ordinary (.strip 0), 22), (.span 7 16 5 43 8, 11)]),
  ((16, 7, 32897), .dual false 6 [(.ordinary (.shifted [7, 15, 15, 15, 15, 15]), 1), (.ordinary (.shifted [7, 7, 7, 7, 7, 15]), 1), (.ordinary (.box 15), 6), (.ordinary (.box 7), 6), (.span 0 4 0 4 1, 6)]),
  ((16, 7, 32929), .dual false 12 [(.ordinary (.shifted [5, 15, 15, 15]), 2), (.ordinary (.shifted [5, 7, 7, 15]), 6), (.ordinary (.box 15), 12), (.ordinary (.box 7), 12), (.ordinary (.strip 5), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 7, 33921), .dual false 2 [(.ordinary (.shifted [10, 10, 15, 15]), 1), (.ordinary (.shifted [7, 7, 10, 10]), 1), (.ordinary (.box 15), 2), (.ordinary (.box 10), 4), (.ordinary (.box 7), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 7, 33953), .dual false 4 [(.ordinary (.shifted [10, 10, 15, 15]), 1), (.ordinary (.shifted [5, 7, 7, 15]), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 10), 1), (.ordinary (.box 7), 4), (.ordinary (.strip 5), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 41089), .dual false 12 [(.ordinary (.shifted [7, 13, 15, 15]), 6), (.ordinary (.shifted [7, 7, 7, 13]), 2), (.ordinary (.box 15), 12), (.ordinary (.strip 13), 3), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 7, 42113), .dual false 4 [(.ordinary (.shifted [7, 13, 15, 15]), 2), (.ordinary (.shifted [7, 7, 10, 10]), 1), (.ordinary (.box 15), 4), (.ordinary (.strip 13), 1), (.ordinary (.strip 10), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 49281), .dual false 1 [(.ordinary (.shifted [7, 14, 14, 15]), 1), (.ordinary (.box 15), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 7), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 7, 49537), .dual false 4 [(.ordinary (.shifted [8, 14, 14, 14]), 2), (.ordinary (.shifted [7, 14, 14, 15]), 4), (.ordinary (.box 15), 4), (.ordinary (.strip 14), 5), (.ordinary (.strip 8), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 513), .dual false 2 [(.ordinary (.closure [9, 9]), 1), (.ordinary (.box 9), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 9, 515), .dual false 6 [(.ordinary (.shifted [1, 9, 9, 9, 9, 9]), 1), (.ordinary (.shifted [1, 1, 1, 1, 1, 9]), 1), (.ordinary (.box 9), 6), (.ordinary (.box 1), 6), (.span 0 4 0 4 1, 6)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_6 : entries16_6.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
