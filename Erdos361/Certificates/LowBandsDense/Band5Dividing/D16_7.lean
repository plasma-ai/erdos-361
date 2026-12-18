module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_7 : List Entry := [
  ((16, 9, 517), .dual false 1 [(.ordinary (.pair 2 9), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 9, 519), .dual false 1 [(.ordinary (.shifted [1, 2, 2, 9]), 1), (.ordinary (.box 9), 1), (.ordinary (.strip 2), 1), (.ordinary (.box 1), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 9, 521), .dual false 3 [(.ordinary (.shifted [3, 9, 9, 9]), 1), (.ordinary (.closure [3, 3]), 1), (.ordinary (.box 9), 3), (.ordinary (.box 3), 3), (.span 0 4 0 4 1, 3)]),
  ((16, 9, 523), .dual false 12 [(.ordinary (.shifted [3, 9, 9, 9]), 2), (.ordinary (.shifted [1, 1, 3, 9]), 6), (.ordinary (.box 9), 12), (.ordinary (.strip 3), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 9, 529), .dual false 12 [(.ordinary (.closure [9, 9]), 4), (.ordinary (.shifted [4, 4, 4, 9, 9]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 9), 12), (.ordinary (.strip 4), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 9, 533), .dual false 60 [(.ordinary (.closure [9, 9, 9]), 14), (.ordinary (.closure [2, 9]), 18), (.ordinary (.shifted [2, 4, 4, 4]), 12), (.ordinary (.onset 0), 30), (.ordinary (.box 9), 60), (.ordinary (.box 4), 12), (.ordinary (.strip 4), 12), (.ordinary (.strip 2), 15), (.ordinary (.strip 0), 15)]),
  ((16, 9, 537), .dual false 12 [(.ordinary (.shifted [3, 9, 9, 9]), 4), (.ordinary (.shifted [3, 3, 4, 4]), 3), (.ordinary (.box 9), 12), (.ordinary (.strip 4), 3), (.ordinary (.strip 3), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 9, 577), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [6, 6, 9, 9]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 9), 2), (.ordinary (.box 6), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 9, 579), .dual false 2 [(.ordinary (.shifted [6, 6, 9, 9]), 1), (.ordinary (.shifted [1, 1, 6, 6]), 1), (.ordinary (.box 9), 2), (.ordinary (.box 6), 4), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 9, 585), .dual false 12 [(.ordinary (.shifted [3, 9, 9, 9]), 4), (.ordinary (.box 9), 12), (.ordinary (.box 3), 4), (.span 0 4 0 4 1, 12), (.span 3 16 4 43 8, 1), (.span 6 8 2 11 4, 3)]),
  ((16, 9, 587), .dual false 4 [(.ordinary (.shifted [6, 6, 9, 9]), 1), (.ordinary (.shifted [1, 1, 3, 9]), 2), (.ordinary (.box 9), 4), (.ordinary (.strip 6), 1), (.ordinary (.strip 3), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 769), .dual false 4 [(.ordinary (.closure [9, 9]), 1), (.ordinary (.closure [8, 9]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 9), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 0), 1)]),
  ((16, 9, 773), .dual false 60 [(.ordinary (.closure [8, 9]), 12), (.ordinary (.shifted [8, 9, 9, 9, 9, 9, 9]), 8), (.ordinary (.shifted [2, 2, 2, 8]), 10), (.ordinary (.onset 0), 24), (.ordinary (.box 9), 60), (.ordinary (.strip 8), 15), (.ordinary (.strip 2), 15), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 9, 775), .dual false 4 [(.ordinary (.shifted [2, 2, 2, 8]), 2), (.ordinary (.shifted [1, 2, 2, 9]), 4), (.ordinary (.box 9), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 2), 5), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 785), .dual false 4 [(.ordinary (.shifted [4, 8, 9, 9]), 2), (.ordinary (.box 9), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 4), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 2561), .dual false 4 [(.ordinary (.closure [9, 9]), 1), (.ordinary (.shifted [9, 9, 11, 11, 11, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.box 9), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 2563), .dual false 12 [(.ordinary (.shifted [1, 9, 9, 11]), 6), (.ordinary (.shifted [1, 1, 1, 11]), 2), (.ordinary (.strip 11), 3), (.ordinary (.box 9), 12), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 9, 2565), .dual false 4 [(.ordinary (.pair 9 11), 4), (.span 0 4 0 4 1, 4), (.span 2 8 2 11 4, 1)]),
  ((16, 9, 2577), .dual false 4 [(.ordinary (.closure [9, 9]), 2), (.ordinary (.shifted [4, 4, 11, 11]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 1), (.ordinary (.box 9), 4), (.ordinary (.strip 4), 1), (.ordinary (.strip 0), 1)]),
  ((16, 9, 2581), .dual false 88 [(.ordinary (.shifted [2, 11, 11, 11, 11]), 11), (.ordinary (.shifted [2, 4, 4, 4]), 23), (.ordinary (.closure [2, 2]), 5), (.ordinary (.onset 0), 44), (.ordinary (.strip 11), 22), (.ordinary (.box 4), 40), (.ordinary (.strip 4), 12), (.ordinary (.strip 2), 22), (.ordinary (.strip 0), 22), (.span 9 16 5 43 8, 11)]),
  ((16, 9, 2625), .dual false 8 [(.ordinary (.closure [11, 11]), 2), (.ordinary (.shifted [6, 6, 9, 9]), 4), (.ordinary (.strip 11), 2), (.ordinary (.box 9), 8), (.ordinary (.box 6), 4), (.ordinary (.strip 6), 1), (.span 0 4 0 4 1, 8)]),
  ((16, 9, 2627), .dual false 4 [(.ordinary (.shifted [1, 9, 9, 11]), 2), (.ordinary (.shifted [1, 1, 6, 6]), 1), (.ordinary (.strip 11), 1), (.ordinary (.box 9), 4), (.ordinary (.strip 6), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 8705), .dual false 4 [(.ordinary (.shifted [9, 9, 9, 9, 13, 13]), 1), (.ordinary (.strip 13), 1), (.ordinary (.box 9), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 9, 8709), .dual false 12 [(.ordinary (.shifted [9, 9, 9, 9, 13, 13]), 1), (.ordinary (.shifted [2, 2, 13, 13]), 3), (.ordinary (.onset 0), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 13), 2), (.ordinary (.box 9), 4), (.ordinary (.strip 2), 3), (.ordinary (.pair 0 9), 8), (.ordinary (.strip 0), 1)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_7 : entries16_7.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
