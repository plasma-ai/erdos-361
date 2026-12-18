module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_0 : List Entry := [
  ((16, 1, 3), .dual false 2 [(.ordinary (.closure [1, 1]), 1), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 1, 7), .dual false 1 [(.ordinary (.pair 1 2), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 1, 11), .dual false 4 [(.ordinary (.closure [1, 1]), 1), (.ordinary (.shifted [1, 1, 3, 3, 3, 3]), 1), (.ordinary (.box 3), 4), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 1, 15), .dual false 4 [(.ordinary (.pair 1 3), 4), (.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 1, 19), .dual false 12 [(.ordinary (.closure [1, 1]), 4), (.ordinary (.shifted [1, 1, 4, 4, 4]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 4), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 1, 23), .dual false 60 [(.ordinary (.shifted [2, 4, 4, 4]), 12), (.ordinary (.closure [1, 2]), 18), (.ordinary (.closure [1, 1, 1]), 14), (.ordinary (.onset 0), 30), (.ordinary (.box 4), 12), (.ordinary (.strip 4), 12), (.ordinary (.strip 2), 15), (.ordinary (.box 1), 60), (.ordinary (.strip 0), 15)]),
  ((16, 1, 27), .dual false 4 [(.ordinary (.shifted [3, 3, 4, 4]), 1), (.ordinary (.closure [1, 1]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 4), 1), (.ordinary (.strip 3), 1), (.ordinary (.box 1), 4), (.ordinary (.strip 0), 1)]),
  ((16, 1, 31), .dual false 88 [(.ordinary (.shifted [3, 3, 4, 4]), 22), (.ordinary (.shifted [2, 4, 4, 4]), 4), (.ordinary (.shifted [2, 2, 2, 2, 2, 4]), 8), (.ordinary (.onset 0), 44), (.ordinary (.box 4), 40), (.ordinary (.strip 4), 12), (.ordinary (.strip 3), 22), (.ordinary (.strip 2), 22), (.ordinary (.strip 0), 22), (.span 1 16 5 43 8, 11)]),
  ((16, 1, 35), .dual false 4 [(.ordinary (.shifted [1, 1, 1, 1, 5, 5]), 1), (.ordinary (.strip 5), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 1, 39), .dual false 12 [(.ordinary (.shifted [2, 2, 5, 5]), 3), (.ordinary (.shifted [1, 1, 1, 1, 5, 5]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 5), 4), (.ordinary (.strip 5), 2), (.ordinary (.strip 2), 3), (.ordinary (.box 1), 4), (.ordinary (.pair 0 1), 8), (.ordinary (.strip 0), 1)]),
  ((16, 1, 43), .dual false 4 [(.ordinary (.shifted [1, 3, 5, 5]), 2), (.ordinary (.closure [1, 1]), 1), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 1, 47), .dual false 4 [(.ordinary (.shifted [2, 2, 5, 5]), 1), (.ordinary (.shifted [1, 3, 5, 5]), 2), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.ordinary (.strip 2), 1), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 1), 2)]),
  ((16, 1, 67), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [1, 1, 6, 6]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 6), 2), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 1, 75), .dual false 8 [(.ordinary (.closure [3, 3]), 2), (.ordinary (.shifted [1, 1, 6, 6]), 4), (.ordinary (.box 6), 4), (.ordinary (.strip 6), 1), (.ordinary (.strip 3), 2), (.ordinary (.box 1), 8), (.span 0 4 0 4 1, 8)]),
  ((16, 1, 99), .dual false 12 [(.ordinary (.shifted [5, 5, 5, 5, 5, 5]), 1), (.ordinary (.shifted [1, 1, 6, 6]), 6), (.ordinary (.box 6), 12), (.ordinary (.strip 5), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 1, 259), .dual false 4 [(.ordinary (.closure [1, 8]), 2), (.ordinary (.closure [1, 1]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 8), 1), (.ordinary (.box 1), 4), (.ordinary (.strip 0), 1)]),
  ((16, 1, 263), .dual false 60 [(.ordinary (.shifted [2, 2, 2, 8]), 10), (.ordinary (.closure [1, 8]), 12), (.ordinary (.shifted [1, 1, 1, 1, 1, 1, 8]), 8), (.ordinary (.onset 0), 24), (.ordinary (.strip 8), 15), (.ordinary (.strip 2), 15), (.ordinary (.box 1), 60), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 1, 275), .dual false 4 [(.ordinary (.shifted [1, 1, 4, 8]), 2), (.ordinary (.strip 8), 1), (.ordinary (.strip 4), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 1, 515), .dual false 6 [(.ordinary (.shifted [1, 9, 9, 9, 9, 9]), 1), (.ordinary (.shifted [1, 1, 1, 1, 1, 9]), 1), (.ordinary (.box 9), 6), (.ordinary (.box 1), 6), (.span 0 4 0 4 1, 6)]),
  ((16, 1, 519), .dual false 1 [(.ordinary (.shifted [1, 2, 2, 9]), 1), (.ordinary (.box 9), 1), (.ordinary (.strip 2), 1), (.ordinary (.box 1), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 1, 523), .dual false 12 [(.ordinary (.shifted [3, 9, 9, 9]), 2), (.ordinary (.shifted [1, 1, 3, 9]), 6), (.ordinary (.box 9), 12), (.ordinary (.strip 3), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 1, 579), .dual false 2 [(.ordinary (.shifted [6, 6, 9, 9]), 1), (.ordinary (.shifted [1, 1, 6, 6]), 1), (.ordinary (.box 9), 2), (.ordinary (.box 6), 4), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 1, 587), .dual false 4 [(.ordinary (.shifted [6, 6, 9, 9]), 1), (.ordinary (.shifted [1, 1, 3, 9]), 2), (.ordinary (.box 9), 4), (.ordinary (.strip 6), 1), (.ordinary (.strip 3), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 1, 775), .dual false 4 [(.ordinary (.shifted [2, 2, 2, 8]), 2), (.ordinary (.shifted [1, 2, 2, 9]), 4), (.ordinary (.box 9), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 2), 5), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_0 : entries16_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
