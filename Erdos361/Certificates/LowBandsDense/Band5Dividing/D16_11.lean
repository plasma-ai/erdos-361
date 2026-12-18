module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_11 : List Entry := [
  ((16, 13, 9347), .dual false 4 [(.ordinary (.shifted [1, 1, 10, 10]), 1), (.ordinary (.shifted [1, 1, 7, 13]), 2), (.ordinary (.box 13), 2), (.ordinary (.strip 10), 1), (.ordinary (.strip 7), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 13), 2)]),
  ((16, 13, 9361), .dual false 88 [(.ordinary (.closure [10, 10]), 5), (.ordinary (.shifted [7, 7, 7, 7, 10]), 11), (.ordinary (.shifted [4, 4, 4, 10]), 23), (.ordinary (.onset 0), 44), (.ordinary (.strip 10), 22), (.ordinary (.strip 7), 22), (.ordinary (.box 4), 40), (.ordinary (.strip 4), 12), (.ordinary (.strip 0), 22), (.span 13 16 5 43 8, 11)]),
  ((16, 13, 9473), .dual false 60 [(.ordinary (.closure [8, 13]), 12), (.ordinary (.shifted [8, 13, 13, 13, 13, 13, 13]), 8), (.ordinary (.shifted [8, 10, 10, 10]), 10), (.ordinary (.onset 0), 24), (.ordinary (.box 13), 60), (.ordinary (.strip 10), 15), (.ordinary (.strip 8), 15), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 13, 9505), .dual false 4 [(.ordinary (.shifted [8, 10, 10, 10]), 2), (.ordinary (.shifted [5, 10, 10, 13]), 4), (.ordinary (.box 13), 4), (.ordinary (.strip 10), 5), (.ordinary (.strip 8), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 24577), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [13, 13, 14, 14]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 14), 2), (.ordinary (.box 13), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 13, 24579), .dual false 12 [(.ordinary (.shifted [13, 13, 14, 14]), 6), (.ordinary (.shifted [1, 1, 1, 1, 1, 1]), 1), (.ordinary (.box 14), 12), (.ordinary (.box 13), 12), (.ordinary (.strip 1), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 13, 24609), .dual false 2 [(.ordinary (.shifted [13, 13, 14, 14]), 1), (.ordinary (.shifted [5, 5, 14, 14]), 1), (.ordinary (.box 14), 4), (.ordinary (.box 13), 2), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 13, 24705), .dual false 8 [(.ordinary (.shifted [13, 13, 14, 14]), 4), (.ordinary (.closure [7, 7]), 2), (.ordinary (.box 14), 4), (.ordinary (.strip 14), 1), (.ordinary (.box 13), 8), (.ordinary (.strip 7), 2), (.span 0 4 0 4 1, 8)]),
  ((16, 13, 24737), .dual false 4 [(.ordinary (.shifted [5, 7, 13, 13]), 2), (.ordinary (.shifted [5, 5, 14, 14]), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 13), 4), (.ordinary (.strip 7), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 40961), .dual false 3 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.shifted [13, 13, 13, 15]), 1), (.ordinary (.box 15), 3), (.ordinary (.box 13), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 13, 40963), .dual false 12 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.shifted [13, 13, 13, 15]), 4), (.ordinary (.shifted [1, 1, 1, 1, 1, 1]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 15), 3), (.ordinary (.box 13), 12), (.ordinary (.strip 1), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 13, 40977), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 15]), 4), (.ordinary (.shifted [4, 4, 15, 15]), 3), (.ordinary (.strip 15), 3), (.ordinary (.box 13), 12), (.ordinary (.strip 4), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 13, 40993), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 15]), 2), (.ordinary (.shifted [5, 5, 13, 15]), 6), (.ordinary (.strip 15), 3), (.ordinary (.box 13), 12), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 13, 57345), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 15]), 4), (.ordinary (.box 15), 4), (.ordinary (.box 13), 12), (.span 0 4 0 4 1, 12), (.span 14 8 2 11 4, 3), (.span 15 16 4 43 8, 1)]),
  ((16, 13, 57347), .dual false 60 [(.ordinary (.closure [15, 15, 15]), 3), (.ordinary (.shifted [13, 13, 13, 15]), 21), (.ordinary (.shifted [1, 1, 1, 1, 1, 1]), 5), (.ordinary (.onset 0), 8), (.ordinary (.strip 15), 15), (.ordinary (.box 13), 60), (.ordinary (.strip 1), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 14 8 2 11 4, 15)]),
  ((16, 13, 57377), .dual false 4 [(.ordinary (.shifted [13, 13, 14, 14]), 1), (.ordinary (.shifted [5, 5, 13, 15]), 2), (.ordinary (.strip 15), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 13), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 14, 16385), .dual false 4 [(.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 14, 16387), .dual false 8 [(.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 14 8 2 11 4, 2)]),
  ((16, 14, 16417), .dual false 4 [(.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 14, 16513), .dual false 1 [(.ordinary (.pair 7 14), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 14, 16515), .dual false 4 [(.ordinary (.shifted [1, 7, 14, 14]), 2), (.ordinary (.box 14), 4), (.ordinary (.strip 7), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 14, 16545), .dual false 8 [(.ordinary (.shifted [5, 5, 5, 5]), 2), (.ordinary (.box 5), 8), (.span 0 4 0 4 1, 8), (.span 7 16 4 43 8, 1), (.span 14 8 2 11 4, 2)]),
  ((16, 14, 16897), .dual false 8 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 9), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 14 8 2 11 4, 2)]),
  ((16, 14, 16899), .dual false 8 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.onset 0), 4), (.ordinary (.strip 9), 2), (.ordinary (.strip 1), 2), (.ordinary (.strip 0), 2), (.span 14 8 2 11 4, 2)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_11 : entries16_11.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
