module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_1 : List Entry := [
  ((16, 1, 2051), .dual false 3 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.shifted [1, 1, 1, 11]), 1), (.ordinary (.box 11), 3), (.ordinary (.box 1), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 1, 2067), .dual false 12 [(.ordinary (.shifted [4, 4, 11, 11]), 3), (.ordinary (.shifted [1, 1, 1, 11]), 4), (.ordinary (.strip 11), 3), (.ordinary (.strip 4), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 1, 2083), .dual false 12 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.shifted [5, 5, 5, 5, 5, 5]), 1), (.ordinary (.shifted [1, 1, 1, 11]), 4), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 3), (.ordinary (.strip 5), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 1, 2115), .dual false 12 [(.ordinary (.shifted [1, 1, 1, 11]), 4), (.ordinary (.box 11), 4), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12), (.span 6 8 2 11 4, 3), (.span 11 16 4 43 8, 1)]),
  ((16, 1, 2147), .dual false 60 [(.ordinary (.closure [11, 11, 11]), 3), (.ordinary (.shifted [5, 5, 5, 5, 5, 5]), 5), (.ordinary (.shifted [1, 1, 1, 11]), 21), (.ordinary (.onset 0), 8), (.ordinary (.strip 11), 15), (.ordinary (.strip 5), 15), (.ordinary (.box 1), 60), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 6 8 2 11 4, 15)]),
  ((16, 1, 2563), .dual false 12 [(.ordinary (.shifted [1, 9, 9, 11]), 6), (.ordinary (.shifted [1, 1, 1, 11]), 2), (.ordinary (.strip 11), 3), (.ordinary (.box 9), 12), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 1, 2627), .dual false 4 [(.ordinary (.shifted [1, 9, 9, 11]), 2), (.ordinary (.shifted [1, 1, 6, 6]), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 9), 4), (.ordinary (.strip 6), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 2, 5), .dual false 4 [(.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 2, 7), .dual false 1 [(.ordinary (.pair 1 2), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 2, 13), .dual false 4 [(.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 2, 15), .dual false 8 [(.ordinary (.shifted [3, 3, 3, 3]), 2), (.ordinary (.box 3), 8), (.span 0 4 0 4 1, 8), (.span 1 16 4 43 8, 1), (.span 2 8 2 11 4, 2)]),
  ((16, 2, 133), .dual false 8 [(.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 7), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 2 8 2 11 4, 2)]),
  ((16, 2, 135), .dual false 4 [(.ordinary (.shifted [1, 2, 2, 7]), 2), (.ordinary (.strip 7), 1), (.ordinary (.box 2), 4), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 2, 517), .dual false 1 [(.ordinary (.pair 2 9), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 2, 645), .dual false 24 [(.ordinary (.shifted [7, 7, 7, 7]), 4), (.ordinary (.closure [2, 9]), 12), (.ordinary (.onset 0), 12), (.ordinary (.strip 9), 6), (.ordinary (.box 7), 8), (.ordinary (.strip 7), 4), (.ordinary (.box 2), 12), (.ordinary (.strip 0), 6), (.span 2 8 2 11 4, 3)]),
  ((16, 2, 2053), .dual false 4 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.box 11), 4), (.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 2, 2061), .dual false 4 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.box 11), 4), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 2, 2181), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 2), (.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.box 11), 8), (.ordinary (.strip 7), 2), (.span 0 4 0 4 1, 8), (.span 2 8 2 11 4, 2)]),
  ((16, 2, 2565), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 2), (.ordinary (.box 11), 8), (.span 0 4 0 4 1, 8), (.span 2 8 2 11 4, 2), (.span 9 16 4 43 8, 1)]),
  ((16, 2, 2693), .dual false 24 [(.ordinary (.closure [9, 9]), 6), (.ordinary (.shifted [11, 11, 11, 11]), 5), (.ordinary (.shifted [7, 7, 7, 7]), 3), (.ordinary (.shifted [2, 2, 2, 11, 11]), 2), (.ordinary (.onset 0), 4), (.ordinary (.box 11), 24), (.ordinary (.strip 9), 6), (.ordinary (.strip 7), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 2 8 2 11 4, 6)]),
  ((16, 2, 32773), .dual false 8 [(.ordinary (.shifted [15, 15, 15, 15]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 15), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 2 8 2 11 4, 2)]),
  ((16, 2, 32775), .dual false 24 [(.ordinary (.shifted [15, 15, 15, 15]), 4), (.ordinary (.closure [1, 2]), 12), (.ordinary (.onset 0), 12), (.ordinary (.box 15), 8), (.ordinary (.strip 15), 4), (.ordinary (.box 2), 12), (.ordinary (.strip 1), 6), (.ordinary (.strip 0), 6), (.span 2 8 2 11 4, 3)]),
  ((16, 2, 32781), .dual false 8 [(.ordinary (.shifted [15, 15, 15, 15]), 1), (.ordinary (.shifted [3, 3, 3, 3]), 2), (.ordinary (.strip 15), 2), (.ordinary (.box 3), 8), (.span 0 4 0 4 1, 8), (.span 2 8 2 11 4, 2)]),
  ((16, 2, 32783), .dual false 24 [(.ordinary (.shifted [15, 15, 15, 15]), 3), (.ordinary (.shifted [3, 3, 3, 3]), 5), (.ordinary (.shifted [2, 2, 2, 3, 3]), 2), (.ordinary (.closure [1, 1]), 6), (.ordinary (.onset 0), 4), (.ordinary (.strip 15), 6), (.ordinary (.box 3), 24), (.ordinary (.strip 1), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 2 8 2 11 4, 6)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_1 : entries16_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
