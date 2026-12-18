module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_8 : List Entry := [
  ((16, 9, 8713), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 13, 13, 13]), 1), (.ordinary (.shifted [3, 9, 9, 9]), 4), (.ordinary (.closure [3, 3]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 3), (.ordinary (.box 9), 12), (.ordinary (.strip 3), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 9, 8769), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 13, 13, 13]), 1), (.ordinary (.shifted [6, 6, 9, 9]), 6), (.ordinary (.strip 13), 3), (.ordinary (.box 9), 12), (.ordinary (.box 6), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 9, 8777), .dual false 60 [(.ordinary (.shifted [13, 13, 13, 13, 13, 13]), 5), (.ordinary (.shifted [3, 9, 9, 9]), 21), (.ordinary (.closure [3, 3, 3]), 3), (.ordinary (.onset 0), 8), (.ordinary (.strip 13), 15), (.ordinary (.box 9), 60), (.ordinary (.strip 3), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 6 8 2 11 4, 15)]),
  ((16, 9, 10753), .dual false 4 [(.ordinary (.shifted [9, 11, 13, 13]), 2), (.ordinary (.closure [9, 9]), 1), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 9), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 10757), .dual false 4 [(.ordinary (.shifted [9, 11, 13, 13]), 2), (.ordinary (.shifted [2, 2, 13, 13]), 1), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 9), 2), (.ordinary (.strip 2), 1), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 9), 2)]),
  ((16, 10, 1025), .dual false 4 [(.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
  ((16, 10, 1033), .dual false 8 [(.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 3), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 1057), .dual false 1 [(.ordinary (.pair 5 10), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 10, 1065), .dual false 4 [(.ordinary (.shifted [3, 5, 10, 10]), 2), (.ordinary (.box 10), 4), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 10, 1153), .dual false 4 [(.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
  ((16, 10, 1161), .dual false 8 [(.ordinary (.shifted [7, 7, 7, 7]), 2), (.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.box 7), 8), (.ordinary (.strip 3), 2), (.span 0 4 0 4 1, 8), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 3073), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 3081), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.onset 0), 4), (.ordinary (.strip 11), 2), (.ordinary (.strip 3), 2), (.ordinary (.strip 0), 2), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 3105), .dual false 24 [(.ordinary (.shifted [11, 11, 11, 11]), 4), (.ordinary (.closure [5, 10]), 12), (.ordinary (.onset 0), 12), (.ordinary (.box 11), 8), (.ordinary (.strip 11), 4), (.ordinary (.box 10), 12), (.ordinary (.strip 5), 6), (.ordinary (.strip 0), 6), (.span 10 8 2 11 4, 3)]),
  ((16, 10, 3113), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.shifted [3, 5, 10, 10]), 4), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 2), (.ordinary (.box 10), 8), (.ordinary (.strip 5), 2), (.ordinary (.strip 3), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 10, 9217), .dual false 1 [(.ordinary (.pair 10 13), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 10, 9225), .dual false 24 [(.ordinary (.closure [10, 13]), 12), (.ordinary (.shifted [3, 3, 3, 3]), 4), (.ordinary (.onset 0), 12), (.ordinary (.strip 13), 6), (.ordinary (.box 10), 12), (.ordinary (.box 3), 8), (.ordinary (.strip 3), 4), (.ordinary (.strip 0), 6), (.span 10 8 2 11 4, 3)]),
  ((16, 10, 9345), .dual false 8 [(.ordinary (.shifted [7, 7, 7, 7]), 2), (.ordinary (.box 7), 8), (.span 0 4 0 4 1, 8), (.span 10 8 2 11 4, 2), (.span 13 16 4 43 8, 1)]),
  ((16, 10, 9353), .dual false 24 [(.ordinary (.closure [13, 13]), 6), (.ordinary (.shifted [7, 7, 10, 10, 10]), 2), (.ordinary (.shifted [7, 7, 7, 7]), 5), (.ordinary (.shifted [3, 3, 3, 3]), 3), (.ordinary (.onset 0), 4), (.ordinary (.strip 13), 6), (.ordinary (.box 7), 24), (.ordinary (.strip 3), 6), (.span 0 4 0 4 1, 16), (.ordinary (.strip 0), 2), (.span 10 8 2 11 4, 6)]),
  ((16, 10, 11265), .dual false 4 [(.ordinary (.shifted [10, 10, 11, 13]), 2), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 10), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 10, 11273), .dual false 8 [(.ordinary (.shifted [10, 10, 11, 13]), 4), (.ordinary (.shifted [3, 3, 3, 3]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 13), 2), (.ordinary (.strip 11), 2), (.ordinary (.box 10), 8), (.ordinary (.strip 3), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1)]),
  ((16, 10, 33793), .dual false 4 [(.ordinary (.shifted [15, 15, 15, 15]), 1), (.ordinary (.box 15), 4), (.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
  ((16, 10, 33825), .dual false 8 [(.ordinary (.shifted [15, 15, 15, 15]), 2), (.ordinary (.box 15), 8), (.span 0 4 0 4 1, 8), (.span 5 16 4 43 8, 1), (.span 10 8 2 11 4, 2)]),
  ((16, 10, 33921), .dual false 4 [(.ordinary (.shifted [15, 15, 15, 15]), 1), (.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.box 15), 4), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_8 : entries16_8.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
