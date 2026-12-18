module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_5 : List Entry := [
  ((16, 6, 577), .dual false 4 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.box 9), 4), (.span 0 4 0 4 1, 4), (.span 6 8 2 11 4, 1)]),
  ((16, 6, 579), .dual false 4 [(.ordinary (.shifted [9, 9, 9, 9]), 1), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.box 9), 4), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4), (.span 6 8 2 11 4, 1)]),
  ((16, 6, 585), .dual false 8 [(.ordinary (.shifted [9, 9, 9, 9]), 2), (.ordinary (.box 9), 8), (.span 0 4 0 4 1, 8), (.span 3 16 4 43 8, 1), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 2113), .dual false 1 [(.ordinary (.pair 6 11), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 6, 2115), .dual false 8 [(.ordinary (.shifted [1, 1, 1, 1]), 2), (.ordinary (.box 1), 8), (.span 0 4 0 4 1, 8), (.span 6 8 2 11 4, 2), (.span 11 16 4 43 8, 1)]),
  ((16, 6, 2145), .dual false 24 [(.ordinary (.closure [6, 11]), 12), (.ordinary (.shifted [5, 5, 5, 5]), 4), (.ordinary (.onset 0), 12), (.ordinary (.strip 11), 6), (.ordinary (.box 6), 12), (.ordinary (.box 5), 8), (.ordinary (.strip 5), 4), (.ordinary (.strip 0), 6), (.span 6 8 2 11 4, 3)]),
  ((16, 6, 2147), .dual false 24 [(.ordinary (.closure [11, 11]), 6), (.ordinary (.shifted [5, 5, 5, 5]), 3), (.ordinary (.shifted [1, 1, 6, 6, 6]), 2), (.ordinary (.shifted [1, 1, 1, 1]), 5), (.ordinary (.onset 0), 4), (.ordinary (.strip 11), 6), (.ordinary (.strip 5), 6), (.ordinary (.box 1), 24), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 6 8 2 11 4, 6)]),
  ((16, 6, 8257), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 8265), .dual false 24 [(.ordinary (.shifted [13, 13, 13, 13]), 4), (.ordinary (.closure [3, 6]), 12), (.ordinary (.onset 0), 12), (.ordinary (.box 13), 8), (.ordinary (.strip 13), 4), (.ordinary (.box 6), 12), (.ordinary (.strip 3), 6), (.ordinary (.strip 0), 6), (.span 6 8 2 11 4, 3)]),
  ((16, 6, 8289), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.onset 0), 4), (.ordinary (.strip 13), 2), (.ordinary (.strip 5), 2), (.ordinary (.strip 0), 2), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 8297), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.shifted [3, 5, 6, 6]), 4), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 2), (.ordinary (.box 6), 8), (.ordinary (.strip 5), 2), (.ordinary (.strip 3), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 6, 8769), .dual false 8 [(.ordinary (.shifted [13, 13, 13, 13]), 1), (.ordinary (.shifted [9, 9, 9, 9]), 2), (.ordinary (.strip 13), 2), (.ordinary (.box 9), 8), (.span 0 4 0 4 1, 8), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 8777), .dual false 24 [(.ordinary (.shifted [13, 13, 13, 13]), 3), (.ordinary (.shifted [9, 9, 9, 9]), 5), (.ordinary (.shifted [6, 6, 6, 9, 9]), 2), (.ordinary (.closure [3, 3]), 6), (.ordinary (.onset 0), 4), (.ordinary (.strip 13), 6), (.ordinary (.box 9), 24), (.ordinary (.strip 3), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 6 8 2 11 4, 6)]),
  ((16, 6, 10305), .dual false 4 [(.ordinary (.shifted [6, 6, 11, 13]), 2), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 6), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 6, 10337), .dual false 8 [(.ordinary (.shifted [6, 6, 11, 13]), 4), (.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 2), (.ordinary (.strip 11), 2), (.ordinary (.box 6), 8), (.ordinary (.strip 5), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 7, 129), .dual false 2 [(.ordinary (.closure [7, 7]), 1), (.ordinary (.box 7), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 7, 137), .dual false 4 [(.ordinary (.shifted [3, 3, 7, 7, 7, 7]), 1), (.ordinary (.box 7), 4), (.ordinary (.strip 3), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 161), .dual false 4 [(.ordinary (.closure [7, 7]), 1), (.ordinary (.shifted [5, 5, 5, 5, 7, 7]), 1), (.ordinary (.box 7), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 169), .dual false 4 [(.ordinary (.closure [7, 7]), 1), (.ordinary (.shifted [3, 3, 5, 7]), 2), (.ordinary (.box 7), 4), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 7, 385), .dual false 4 [(.ordinary (.closure [7, 8]), 2), (.ordinary (.closure [7, 7]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 8), 1), (.ordinary (.box 7), 4), (.ordinary (.strip 0), 1)]),
  ((16, 7, 1153), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [7, 7, 10, 10]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 10), 2), (.ordinary (.box 7), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 7, 1161), .dual false 12 [(.ordinary (.shifted [7, 7, 10, 10]), 6), (.ordinary (.shifted [3, 3, 3, 3, 3, 3]), 1), (.ordinary (.box 10), 12), (.ordinary (.box 7), 12), (.ordinary (.strip 3), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 7, 1185), .dual false 8 [(.ordinary (.shifted [7, 7, 10, 10]), 4), (.ordinary (.closure [5, 5]), 2), (.ordinary (.box 10), 4), (.ordinary (.strip 10), 1), (.ordinary (.box 7), 8), (.ordinary (.strip 5), 2), (.span 0 4 0 4 1, 8)]),
  ((16, 7, 4225), .dual false 12 [(.ordinary (.closure [7, 7]), 4), (.ordinary (.shifted [7, 7, 12, 12, 12]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 12), 3), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_5 : entries16_5.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
