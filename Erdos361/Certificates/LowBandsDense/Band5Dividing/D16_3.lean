module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_3 : List Entry := [
  ((16, 3, 4169), .dual false 60 [(.ordinary (.shifted [6, 12, 12, 12]), 12), (.ordinary (.closure [3, 6]), 18), (.ordinary (.closure [3, 3, 3]), 14), (.ordinary (.onset 0), 30), (.ordinary (.box 12), 12), (.ordinary (.strip 12), 12), (.ordinary (.strip 6), 15), (.ordinary (.box 3), 60), (.ordinary (.strip 0), 15)]),
  ((16, 3, 4361), .dual false 4 [(.ordinary (.shifted [3, 3, 8, 12]), 2), (.ordinary (.strip 12), 1), (.ordinary (.strip 8), 1), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 3, 4617), .dual false 4 [(.ordinary (.shifted [9, 9, 12, 12]), 1), (.ordinary (.closure [3, 3]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 12), 1), (.ordinary (.strip 9), 1), (.ordinary (.box 3), 4), (.ordinary (.strip 0), 1)]),
  ((16, 3, 4681), .dual false 88 [(.ordinary (.shifted [9, 9, 12, 12]), 22), (.ordinary (.shifted [6, 12, 12, 12]), 4), (.ordinary (.shifted [6, 6, 6, 6, 6, 12]), 8), (.ordinary (.onset 0), 44), (.ordinary (.box 12), 40), (.ordinary (.strip 12), 12), (.ordinary (.strip 9), 22), (.ordinary (.strip 6), 22), (.ordinary (.strip 0), 22), (.span 3 16 5 43 8, 11)]),
  ((16, 3, 32777), .dual false 4 [(.ordinary (.shifted [3, 3, 3, 3, 15, 15]), 1), (.ordinary (.strip 15), 1), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 3, 32779), .dual false 12 [(.ordinary (.shifted [15, 15, 15, 15, 15, 15]), 1), (.ordinary (.shifted [1, 3, 3, 3]), 4), (.ordinary (.closure [1, 1]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 15), 3), (.ordinary (.box 3), 12), (.ordinary (.strip 1), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 3, 32781), .dual false 12 [(.ordinary (.shifted [15, 15, 15, 15, 15, 15]), 1), (.ordinary (.shifted [2, 2, 3, 3]), 6), (.ordinary (.strip 15), 3), (.ordinary (.box 3), 12), (.ordinary (.box 2), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 3, 32783), .dual false 60 [(.ordinary (.shifted [15, 15, 15, 15, 15, 15]), 5), (.ordinary (.shifted [1, 3, 3, 3]), 21), (.ordinary (.closure [1, 1, 1]), 3), (.ordinary (.onset 0), 8), (.ordinary (.strip 15), 15), (.ordinary (.box 3), 60), (.ordinary (.strip 1), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 2 8 2 11 4, 15)]),
  ((16, 3, 32841), .dual false 12 [(.ordinary (.shifted [6, 6, 15, 15]), 3), (.ordinary (.shifted [3, 3, 3, 3, 15, 15]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 15), 2), (.ordinary (.strip 6), 3), (.ordinary (.box 3), 4), (.ordinary (.pair 0 3), 8), (.ordinary (.strip 0), 1)]),
  ((16, 3, 33289), .dual false 4 [(.ordinary (.shifted [3, 9, 15, 15]), 2), (.ordinary (.closure [3, 3]), 1), (.ordinary (.strip 15), 1), (.ordinary (.strip 9), 1), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 3, 33353), .dual false 4 [(.ordinary (.shifted [6, 6, 15, 15]), 1), (.ordinary (.shifted [3, 9, 15, 15]), 2), (.ordinary (.strip 15), 1), (.ordinary (.strip 9), 1), (.ordinary (.strip 6), 1), (.ordinary (.box 3), 2), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 3), 2)]),
  ((16, 5, 33), .dual false 2 [(.ordinary (.closure [5, 5]), 1), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 5, 49), .dual false 12 [(.ordinary (.closure [5, 5]), 4), (.ordinary (.shifted [4, 4, 4, 5, 5]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 5), 12), (.ordinary (.strip 4), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 5, 161), .dual false 3 [(.ordinary (.closure [7, 7]), 1), (.ordinary (.shifted [5, 5, 5, 7]), 1), (.ordinary (.box 7), 3), (.ordinary (.box 5), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 5, 177), .dual false 12 [(.ordinary (.shifted [5, 5, 5, 7]), 4), (.ordinary (.shifted [4, 4, 7, 7]), 3), (.ordinary (.strip 7), 3), (.ordinary (.box 5), 12), (.ordinary (.strip 4), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 5, 289), .dual false 4 [(.ordinary (.closure [5, 8]), 2), (.ordinary (.closure [5, 5]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 8), 1), (.ordinary (.box 5), 4), (.ordinary (.strip 0), 1)]),
  ((16, 5, 305), .dual false 4 [(.ordinary (.shifted [4, 5, 5, 8]), 2), (.ordinary (.strip 8), 1), (.ordinary (.box 5), 4), (.ordinary (.strip 4), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 545), .dual false 4 [(.ordinary (.shifted [5, 5, 5, 5, 9, 9]), 1), (.ordinary (.strip 9), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 673), .dual false 12 [(.ordinary (.shifted [9, 9, 9, 9, 9, 9]), 1), (.ordinary (.closure [7, 7]), 1), (.ordinary (.shifted [5, 5, 5, 7]), 4), (.ordinary (.onset 0), 2), (.ordinary (.strip 9), 3), (.ordinary (.strip 7), 3), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 5, 1057), .dual false 1 [(.ordinary (.pair 5 10), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 5, 1073), .dual false 60 [(.ordinary (.closure [5, 10]), 18), (.ordinary (.closure [5, 5, 5]), 14), (.ordinary (.shifted [4, 4, 4, 10]), 12), (.ordinary (.onset 0), 30), (.ordinary (.strip 10), 15), (.ordinary (.box 5), 60), (.ordinary (.box 4), 12), (.ordinary (.strip 4), 12), (.ordinary (.strip 0), 15)]),
  ((16, 5, 1313), .dual false 60 [(.ordinary (.shifted [8, 10, 10, 10]), 10), (.ordinary (.closure [5, 8]), 12), (.ordinary (.shifted [5, 5, 5, 5, 5, 5, 8]), 8), (.ordinary (.onset 0), 24), (.ordinary (.strip 10), 15), (.ordinary (.strip 8), 15), (.ordinary (.box 5), 60), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 5, 1569), .dual false 12 [(.ordinary (.shifted [9, 9, 10, 10]), 3), (.ordinary (.shifted [5, 5, 5, 5, 9, 9]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 10), 3), (.ordinary (.box 9), 4), (.ordinary (.strip 9), 2), (.ordinary (.box 5), 4), (.ordinary (.pair 0 5), 8), (.ordinary (.strip 0), 1)]),
  ((16, 5, 8225), .dual false 6 [(.ordinary (.shifted [5, 13, 13, 13, 13, 13]), 1), (.ordinary (.shifted [5, 5, 5, 5, 5, 13]), 1), (.ordinary (.box 13), 6), (.ordinary (.box 5), 6), (.span 0 4 0 4 1, 6)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_3 : entries16_3.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
