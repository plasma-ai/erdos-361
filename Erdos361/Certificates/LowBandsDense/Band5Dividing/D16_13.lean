module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_13 : List Entry := [
  ((16, 15, 35841), .dual false 12 [(.ordinary (.shifted [11, 11, 11, 11, 11, 11]), 1), (.ordinary (.shifted [10, 10, 15, 15]), 6), (.ordinary (.box 15), 12), (.ordinary (.strip 11), 3), (.ordinary (.box 10), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 15, 35873), .dual false 60 [(.ordinary (.shifted [11, 11, 11, 11, 11, 11]), 5), (.ordinary (.shifted [5, 15, 15, 15]), 21), (.ordinary (.closure [5, 5, 5]), 3), (.ordinary (.onset 0), 8), (.ordinary (.box 15), 60), (.ordinary (.strip 11), 15), (.ordinary (.strip 5), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 10 8 2 11 4, 15)]),
  ((16, 15, 36865), .dual false 12 [(.ordinary (.closure [15, 15]), 4), (.ordinary (.shifted [12, 12, 12, 15, 15]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 12), (.ordinary (.strip 12), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 15, 36897), .dual false 12 [(.ordinary (.shifted [5, 15, 15, 15]), 4), (.ordinary (.shifted [5, 5, 12, 12]), 3), (.ordinary (.box 15), 12), (.ordinary (.strip 12), 3), (.ordinary (.strip 5), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 15, 37121), .dual false 4 [(.ordinary (.shifted [8, 12, 15, 15]), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 12), 1), (.ordinary (.strip 8), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 40961), .dual false 4 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.shifted [13, 13, 13, 13, 15, 15]), 1), (.ordinary (.box 15), 4), (.ordinary (.box 13), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 41089), .dual false 12 [(.ordinary (.shifted [7, 13, 15, 15]), 6), (.ordinary (.shifted [7, 7, 7, 13]), 2), (.ordinary (.box 15), 12), (.ordinary (.strip 13), 3), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 15, 41985), .dual false 8 [(.ordinary (.closure [13, 13]), 2), (.ordinary (.shifted [10, 10, 15, 15]), 4), (.ordinary (.box 15), 8), (.ordinary (.strip 13), 2), (.ordinary (.box 10), 4), (.ordinary (.strip 10), 1), (.span 0 4 0 4 1, 8)]),
  ((16, 15, 42113), .dual false 4 [(.ordinary (.shifted [7, 13, 15, 15]), 2), (.ordinary (.shifted [7, 7, 10, 10]), 1), (.ordinary (.box 15), 4), (.ordinary (.strip 13), 1), (.ordinary (.strip 10), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 43009), .dual false 4 [(.ordinary (.closure [15, 15]), 1), (.ordinary (.shifted [11, 11, 13, 15]), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 45057), .dual false 4 [(.ordinary (.closure [15, 15]), 2), (.ordinary (.shifted [12, 12, 13, 13]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 13), 1), (.ordinary (.strip 12), 1), (.ordinary (.strip 0), 1)]),
  ((16, 15, 49153), .dual false 1 [(.ordinary (.pair 14 15), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 15, 49281), .dual false 1 [(.ordinary (.shifted [7, 14, 14, 15]), 1), (.ordinary (.box 15), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 7), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 15, 49409), .dual false 60 [(.ordinary (.closure [8, 15]), 12), (.ordinary (.shifted [8, 15, 15, 15, 15, 15, 15]), 8), (.ordinary (.shifted [8, 14, 14, 14]), 10), (.ordinary (.onset 0), 24), (.ordinary (.box 15), 60), (.ordinary (.strip 14), 15), (.ordinary (.strip 8), 15), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 12)]),
  ((16, 15, 49537), .dual false 4 [(.ordinary (.shifted [8, 14, 14, 14]), 2), (.ordinary (.shifted [7, 14, 14, 15]), 4), (.ordinary (.box 15), 4), (.ordinary (.strip 14), 5), (.ordinary (.strip 8), 1), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 15, 51201), .dual false 12 [(.ordinary (.shifted [11, 11, 15, 15, 15, 15]), 1), (.ordinary (.shifted [11, 11, 14, 14]), 3), (.ordinary (.onset 0), 2), (.ordinary (.box 15), 4), (.ordinary (.strip 14), 3), (.ordinary (.box 11), 4), (.ordinary (.strip 11), 2), (.ordinary (.pair 0 15), 8), (.ordinary (.strip 0), 1)]),
  ((16, 15, 53249), .dual false 60 [(.ordinary (.closure [15, 15, 15]), 14), (.ordinary (.closure [14, 15]), 18), (.ordinary (.shifted [12, 12, 12, 14]), 12), (.ordinary (.onset 0), 30), (.ordinary (.box 15), 60), (.ordinary (.strip 14), 15), (.ordinary (.box 12), 12), (.ordinary (.strip 12), 12), (.ordinary (.strip 0), 15)]),
  ((16, 15, 57345), .dual false 4 [(.ordinary (.pair 13 15), 4), (.span 0 4 0 4 1, 4), (.span 14 8 2 11 4, 1)]),
  ((16, 15, 59393), .dual false 4 [(.ordinary (.shifted [11, 11, 14, 14]), 1), (.ordinary (.shifted [11, 11, 13, 15]), 2), (.ordinary (.box 15), 2), (.ordinary (.strip 14), 1), (.ordinary (.strip 13), 1), (.ordinary (.strip 11), 1), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 15), 2)]),
  ((16, 15, 61441), .dual false 88 [(.ordinary (.closure [14, 14]), 5), (.ordinary (.shifted [13, 13, 13, 13, 14]), 11), (.ordinary (.shifted [12, 12, 12, 14]), 23), (.ordinary (.onset 0), 44), (.ordinary (.strip 14), 22), (.ordinary (.strip 13), 22), (.ordinary (.box 12), 40), (.ordinary (.strip 12), 12), (.ordinary (.strip 0), 22), (.span 15 16 5 43 8, 11)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_13 : entries16_13.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
