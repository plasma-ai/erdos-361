module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries12_1 : List Entry := [
  ((12, 7, 129), .dual false 2 [(.ordinary (.closure [7, 7]), 1), (.ordinary (.box 7), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 7, 131), .dual false 4 [(.ordinary (.shifted [1, 7, 7, 7]), 1), (.ordinary (.shifted [1, 1, 1, 7]), 1), (.ordinary (.box 7), 4), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 7, 133), .dual false 2 [(.span 0 4 0 4 1, 2), (.span 2 6 2 2 1, 2), (.span 7 12 3 9 2, 1)]),
  ((12, 7, 145), .dual false 2 [(.ordinary (.shifted [4, 4, 7, 7]), 1), (.ordinary (.box 7), 2), (.ordinary (.strip 4), 1), (.span 0 4 0 4 1, 2)]),
  ((12, 7, 147), .dual false 16 [(.ordinary (.shifted [1, 7, 7, 7]), 5), (.ordinary (.shifted [1, 1, 4, 4]), 4), (.ordinary (.shifted [1, 1, 1, 7]), 1), (.ordinary (.box 7), 16), (.ordinary (.strip 4), 4), (.ordinary (.box 1), 16), (.span 0 4 0 4 1, 16)]),
  ((12, 7, 193), .dual false 12 [(.ordinary (.closure [6, 7]), 4), (.ordinary (.shifted [6, 7, 7, 7, 7]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 7), 12), (.ordinary (.strip 6), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 7, 641), .dual false 12 [(.ordinary (.shifted [7, 9, 9, 9]), 2), (.ordinary (.closure [7, 7]), 5), (.ordinary (.onset 0), 2), (.ordinary (.strip 9), 3), (.ordinary (.box 7), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 7, 645), .dual false 4 [(.ordinary (.shifted [2, 2, 9, 9]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 9), 1), (.ordinary (.strip 2), 1), (.ordinary (.strip 0), 1), (.span 7 12 4 9 2, 2)]),
  ((12, 10, 1025), .dual false 4 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [10, 10, 10, 10]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 10), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 10, 1027), .dual false 8 [(.ordinary (.shifted [10, 10, 10, 10]), 2), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.box 10), 8), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 8)]),
  ((12, 10, 1057), .dual false 4 [(.ordinary (.shifted [10, 10, 10, 10]), 1), (.ordinary (.box 10), 4), (.span 0 4 0 4 1, 4), (.span 5 12 3 9 2, 2)]),
  ((12, 10, 1153), .dual false 8 [(.ordinary (.shifted [10, 10, 10, 10]), 2), (.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.box 10), 8), (.ordinary (.strip 7), 2), (.span 0 4 0 4 1, 8)]),
  ((12, 10, 1155), .dual false 8 [(.ordinary (.shifted [10, 10, 10, 10]), 2), (.ordinary (.shifted [7, 7, 7, 7]), 1), (.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.box 10), 8), (.ordinary (.strip 7), 2), (.ordinary (.strip 1), 2), (.span 0 4 0 4 1, 8)]),
  ((12, 10, 1185), .dual false 16 [(.ordinary (.shifted [10, 10, 10, 10]), 1), (.ordinary (.shifted [7, 7, 7, 7]), 2), (.ordinary (.shifted [5, 5, 10, 10, 10]), 4), (.ordinary (.onset 0), 2), (.ordinary (.box 10), 16), (.ordinary (.strip 7), 4), (.ordinary (.strip 5), 4), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 1)]),
  ((12, 10, 3073), .dual false 4 [(.ordinary (.shifted [10, 10, 10, 10]), 1), (.ordinary (.box 10), 4), (.span 0 4 0 4 1, 4), (.span 11 12 3 9 2, 2)]),
  ((12, 10, 3075), .dual false 16 [(.ordinary (.shifted [10, 10, 10, 11, 11]), 4), (.ordinary (.shifted [10, 10, 10, 10]), 1), (.ordinary (.shifted [1, 1, 1, 1]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 4), (.ordinary (.box 10), 16), (.ordinary (.strip 1), 4), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 1)]),
  ((12, 11, 2049), .dual false 2 [(.ordinary (.closure [11, 11]), 1), (.ordinary (.box 11), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 11, 2081), .dual false 4 [(.ordinary (.shifted [5, 11, 11, 11]), 1), (.ordinary (.shifted [5, 5, 5, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 11, 2113), .dual false 12 [(.ordinary (.closure [6, 11]), 4), (.ordinary (.shifted [6, 11, 11, 11, 11]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 11), 12), (.ordinary (.strip 6), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 11, 2305), .dual false 2 [(.ordinary (.shifted [8, 8, 11, 11]), 1), (.ordinary (.box 11), 2), (.ordinary (.strip 8), 1), (.span 0 4 0 4 1, 2)]),
  ((12, 11, 2337), .dual false 16 [(.ordinary (.shifted [5, 11, 11, 11]), 5), (.ordinary (.shifted [5, 5, 8, 8]), 4), (.ordinary (.shifted [5, 5, 5, 11]), 1), (.ordinary (.box 11), 16), (.ordinary (.strip 8), 4), (.ordinary (.box 5), 16), (.span 0 4 0 4 1, 16)]),
  ((12, 11, 2561), .dual false 12 [(.ordinary (.closure [11, 11]), 5), (.ordinary (.shifted [9, 9, 9, 11]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 11), 12), (.ordinary (.strip 9), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 11, 3073), .dual false 2 [(.span 0 4 0 4 1, 2), (.span 10 6 2 2 1, 2), (.span 11 12 3 9 2, 1)]),
  ((12, 11, 3585), .dual false 4 [(.ordinary (.shifted [9, 9, 10, 10]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 10), 1), (.ordinary (.strip 9), 1), (.ordinary (.strip 0), 1), (.span 11 12 4 9 2, 2)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked12_1 : entries12_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
