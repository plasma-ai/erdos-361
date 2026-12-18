module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_9 : List Entry := [
  ((16, 10, 35841), .dual false 8 [(.ordinary (.shifted [15, 15, 15, 15]), 2), (.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.box 15), 8), (.ordinary (.strip 11), 2), (.span 0 4 0 4 1, 8), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 35873), .dual false 24 [(.ordinary (.shifted [15, 15, 15, 15]), 5), (.ordinary (.shifted [11, 11, 11, 11]), 3), (.ordinary (.shifted [10, 10, 10, 15, 15]), 2), (.ordinary (.closure [5, 5]), 6), (.ordinary (.onset 0), 4), (.ordinary (.box 15), 24), (.ordinary (.strip 11), 6), (.ordinary (.strip 5), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 10 8 2 11 4, 6)]),
  ((16, 11, 2049), .dual false 2 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.box 11), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 11, 2051), .dual false 4 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.shifted [1, 1, 1, 1, 11, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2053), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [2, 2, 11, 11]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 11), 2), (.ordinary (.box 2), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 11, 2055), .dual false 8 [(.ordinary (.shifted [2, 2, 11, 11]), 4), (.ordinary (.closure [1, 1]), 2), (.ordinary (.box 11), 8), (.ordinary (.box 2), 4), (.ordinary (.strip 2), 1), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 8)]),
  ((16, 11, 2057), .dual false 6 [(.ordinary (.shifted [3, 11, 11, 11, 11, 11]), 1), (.ordinary (.shifted [3, 3, 3, 3, 3, 11]), 1), (.ordinary (.box 11), 6), (.ordinary (.box 3), 6), (.span 0 4 0 4 1, 6)]),
  ((16, 11, 2059), .dual false 12 [(.ordinary (.shifted [1, 3, 11, 11]), 6), (.ordinary (.shifted [1, 3, 3, 3]), 2), (.ordinary (.box 11), 12), (.ordinary (.box 3), 12), (.ordinary (.strip 1), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 11, 2061), .dual false 2 [(.ordinary (.shifted [2, 2, 11, 11]), 1), (.ordinary (.shifted [2, 2, 3, 3]), 1), (.ordinary (.box 11), 2), (.ordinary (.box 3), 2), (.ordinary (.box 2), 4), (.span 0 4 0 4 1, 2)]),
  ((16, 11, 2063), .dual false 4 [(.ordinary (.shifted [2, 2, 3, 3]), 1), (.ordinary (.shifted [1, 3, 11, 11]), 2), (.ordinary (.box 11), 4), (.ordinary (.box 3), 4), (.ordinary (.strip 2), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2113), .dual false 1 [(.ordinary (.pair 6 11), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 11, 2115), .dual false 4 [(.ordinary (.pair 1 11), 4), (.span 0 4 0 4 1, 4), (.span 6 8 2 11 4, 1)]),
  ((16, 11, 2121), .dual false 1 [(.ordinary (.shifted [3, 6, 6, 11]), 1), (.ordinary (.box 11), 1), (.ordinary (.strip 6), 1), (.ordinary (.box 3), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 11, 2177), .dual false 4 [(.ordinary (.shifted [7, 7, 11, 11, 11, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.strip 7), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2179), .dual false 4 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.shifted [1, 7, 7, 11]), 2), (.ordinary (.box 11), 4), (.ordinary (.strip 7), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2181), .dual false 12 [(.ordinary (.shifted [7, 7, 7, 7, 7, 7]), 1), (.ordinary (.shifted [2, 2, 11, 11]), 6), (.ordinary (.box 11), 12), (.ordinary (.strip 7), 3), (.ordinary (.box 2), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 11, 2241), .dual false 12 [(.ordinary (.shifted [7, 7, 11, 11, 11, 11]), 1), (.ordinary (.shifted [6, 6, 7, 7]), 3), (.ordinary (.onset 0), 2), (.ordinary (.box 11), 4), (.ordinary (.box 7), 4), (.ordinary (.strip 7), 2), (.ordinary (.strip 6), 3), (.ordinary (.pair 0 11), 8), (.ordinary (.strip 0), 1)]),
  ((16, 11, 2243), .dual false 4 [(.ordinary (.shifted [6, 6, 7, 7]), 1), (.ordinary (.shifted [1, 7, 7, 11]), 2), (.ordinary (.box 11), 2), (.ordinary (.strip 7), 1), (.ordinary (.strip 6), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 11), 2)]),
  ((16, 11, 2305), .dual false 4 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.closure [8, 11]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 11), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 0), 1)]),
  ((16, 11, 2369), .dual false 60 [(.ordinary (.closure [8, 11]), 12), (.ordinary (.shifted [8, 11, 11, 11, 11, 11, 11]), 8), (.ordinary (.shifted [6, 6, 6, 8]), 10), (.ordinary (.onset 0), 24), (.ordinary (.box 11), 60), (.ordinary (.strip 8), 15), (.ordinary (.strip 6), 15), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 11, 2377), .dual false 4 [(.ordinary (.shifted [6, 6, 6, 8]), 2), (.ordinary (.shifted [3, 6, 6, 11]), 4), (.ordinary (.box 11), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 6), 5), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2561), .dual false 3 [(.ordinary (.shifted [9, 11, 11, 11]), 1), (.ordinary (.closure [9, 9]), 1), (.ordinary (.box 11), 3), (.ordinary (.box 9), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 11, 2565), .dual false 12 [(.ordinary (.shifted [9, 11, 11, 11]), 4), (.ordinary (.box 11), 12), (.ordinary (.box 9), 4), (.span 0 4 0 4 1, 12), (.span 2 8 2 11 4, 3), (.span 9 16 4 43 8, 1)]),
  ((16, 11, 2569), .dual false 12 [(.ordinary (.shifted [9, 11, 11, 11]), 2), (.ordinary (.shifted [3, 3, 9, 11]), 6), (.ordinary (.box 11), 12), (.ordinary (.strip 9), 3), (.ordinary (.box 3), 12), (.span 0 4 0 4 1, 12)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_9 : entries16_9.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
