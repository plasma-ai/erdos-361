module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_10 : List Entry := [
  ((16, 11, 2573), .dual false 4 [(.ordinary (.shifted [3, 3, 9, 11]), 2), (.ordinary (.shifted [2, 2, 11, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.strip 9), 1), (.ordinary (.box 3), 4), (.ordinary (.strip 2), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 2689), .dual false 12 [(.ordinary (.shifted [9, 11, 11, 11]), 4), (.ordinary (.closure [9, 9]), 1), (.ordinary (.shifted [7, 7, 7, 7, 7, 7]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 11), 12), (.ordinary (.strip 9), 3), (.ordinary (.strip 7), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 11, 2693), .dual false 60 [(.ordinary (.shifted [9, 11, 11, 11]), 21), (.ordinary (.closure [9, 9, 9]), 3), (.ordinary (.shifted [7, 7, 7, 7, 7, 7]), 5), (.ordinary (.onset 0), 8), (.ordinary (.box 11), 60), (.ordinary (.strip 9), 15), (.ordinary (.strip 7), 15), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 2 8 2 11 4, 15)]),
  ((16, 11, 6145), .dual false 12 [(.ordinary (.closure [11, 11]), 4), (.ordinary (.shifted [11, 11, 12, 12, 12]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 12), 3), (.ordinary (.box 11), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 11, 6147), .dual false 4 [(.ordinary (.closure [11, 11]), 2), (.ordinary (.shifted [1, 1, 12, 12]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 12), 1), (.ordinary (.box 11), 4), (.ordinary (.strip 1), 1), (.ordinary (.strip 0), 1)]),
  ((16, 11, 6209), .dual false 60 [(.ordinary (.closure [11, 11, 11]), 14), (.ordinary (.shifted [6, 12, 12, 12]), 12), (.ordinary (.closure [6, 11]), 18), (.ordinary (.onset 0), 30), (.ordinary (.box 12), 12), (.ordinary (.strip 12), 12), (.ordinary (.box 11), 60), (.ordinary (.strip 6), 15), (.ordinary (.strip 0), 15)]),
  ((16, 11, 6211), .dual false 88 [(.ordinary (.shifted [6, 6, 6, 12, 12]), 8), (.ordinary (.shifted [6, 6, 6, 6, 6, 12]), 4), (.ordinary (.shifted [1, 1, 12, 12]), 22), (.ordinary (.onset 0), 44), (.ordinary (.box 12), 40), (.ordinary (.strip 12), 12), (.ordinary (.strip 6), 22), (.ordinary (.strip 1), 22), (.ordinary (.strip 0), 22), (.span 11 16 5 43 8, 11)]),
  ((16, 11, 6401), .dual false 4 [(.ordinary (.shifted [8, 11, 11, 12]), 2), (.ordinary (.strip 12), 1), (.ordinary (.box 11), 4), (.ordinary (.strip 8), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 11, 6657), .dual false 12 [(.ordinary (.shifted [9, 11, 11, 11]), 4), (.ordinary (.shifted [9, 9, 12, 12]), 3), (.ordinary (.strip 12), 3), (.ordinary (.box 11), 12), (.ordinary (.strip 9), 3), (.span 0 4 0 4 1, 12)]),
  ((16, 13, 8193), .dual false 2 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.box 13), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 13, 8195), .dual false 4 [(.ordinary (.shifted [1, 1, 13, 13, 13, 13]), 1), (.ordinary (.box 13), 4), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 8209), .dual false 12 [(.ordinary (.closure [13, 13]), 4), (.ordinary (.shifted [4, 4, 4, 13, 13]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 13), 12), (.ordinary (.strip 4), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((16, 13, 8225), .dual false 6 [(.ordinary (.shifted [5, 13, 13, 13, 13, 13]), 1), (.ordinary (.shifted [5, 5, 5, 5, 5, 13]), 1), (.ordinary (.box 13), 6), (.ordinary (.box 5), 6), (.span 0 4 0 4 1, 6)]),
  ((16, 13, 8321), .dual false 4 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.shifted [7, 7, 7, 7, 13, 13]), 1), (.ordinary (.box 13), 4), (.ordinary (.box 7), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 8323), .dual false 4 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.shifted [1, 1, 7, 13]), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 7), 1), (.ordinary (.strip 1), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 8337), .dual false 4 [(.ordinary (.closure [13, 13]), 2), (.ordinary (.shifted [4, 4, 7, 7]), 1), (.ordinary (.onset 0), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 7), 1), (.ordinary (.strip 4), 1), (.ordinary (.strip 0), 1)]),
  ((16, 13, 8353), .dual false 12 [(.ordinary (.shifted [5, 7, 13, 13]), 6), (.ordinary (.shifted [5, 5, 5, 7]), 2), (.ordinary (.box 13), 12), (.ordinary (.strip 7), 3), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 13, 8449), .dual false 4 [(.ordinary (.closure [13, 13]), 1), (.ordinary (.closure [8, 13]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 0), 1)]),
  ((16, 13, 8465), .dual false 4 [(.ordinary (.shifted [4, 8, 13, 13]), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 8), 1), (.ordinary (.strip 4), 1), (.span 0 4 0 4 1, 4)]),
  ((16, 13, 9217), .dual false 1 [(.ordinary (.pair 10 13), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 13, 9219), .dual false 12 [(.ordinary (.shifted [1, 1, 13, 13, 13, 13]), 1), (.ordinary (.shifted [1, 1, 10, 10]), 3), (.ordinary (.onset 0), 2), (.ordinary (.box 13), 4), (.ordinary (.strip 10), 3), (.ordinary (.box 1), 4), (.ordinary (.strip 1), 2), (.ordinary (.pair 0 13), 8), (.ordinary (.strip 0), 1)]),
  ((16, 13, 9233), .dual false 60 [(.ordinary (.closure [13, 13, 13]), 14), (.ordinary (.closure [10, 13]), 18), (.ordinary (.shifted [4, 4, 4, 10]), 12), (.ordinary (.onset 0), 30), (.ordinary (.box 13), 60), (.ordinary (.strip 10), 15), (.ordinary (.box 4), 12), (.ordinary (.strip 4), 12), (.ordinary (.strip 0), 15)]),
  ((16, 13, 9249), .dual false 1 [(.ordinary (.shifted [5, 10, 10, 13]), 1), (.ordinary (.box 13), 1), (.ordinary (.strip 10), 1), (.ordinary (.box 5), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 13, 9345), .dual false 4 [(.ordinary (.pair 7 13), 4), (.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_10 : entries16_10.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
