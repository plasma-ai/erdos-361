module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries12_0 : List Entry := [
  ((12, 1, 3), .dual false 2 [(.ordinary (.closure [1, 1]), 1), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 1, 7), .dual false 2 [(.span 0 4 0 4 1, 2), (.span 1 12 3 9 2, 1), (.span 2 6 2 2 1, 2)]),
  ((12, 1, 11), .dual false 12 [(.ordinary (.shifted [1, 3, 3, 3]), 2), (.ordinary (.closure [1, 1]), 5), (.ordinary (.onset 0), 2), (.ordinary (.strip 3), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 1, 15), .dual false 4 [(.ordinary (.shifted [2, 2, 3, 3]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 3), 1), (.ordinary (.strip 2), 1), (.ordinary (.strip 0), 1), (.span 1 12 4 9 2, 2)]),
  ((12, 1, 19), .dual false 2 [(.ordinary (.shifted [1, 1, 4, 4]), 1), (.ordinary (.strip 4), 1), (.ordinary (.box 1), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 1, 67), .dual false 12 [(.ordinary (.closure [1, 6]), 4), (.ordinary (.shifted [1, 1, 1, 1, 6]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 6), 3), (.ordinary (.box 1), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 1, 131), .dual false 4 [(.ordinary (.shifted [1, 7, 7, 7]), 1), (.ordinary (.shifted [1, 1, 1, 7]), 1), (.ordinary (.box 7), 4), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 1, 147), .dual false 16 [(.ordinary (.shifted [1, 7, 7, 7]), 5), (.ordinary (.shifted [1, 1, 4, 4]), 4), (.ordinary (.shifted [1, 1, 1, 7]), 1), (.ordinary (.box 7), 16), (.ordinary (.strip 4), 4), (.ordinary (.box 1), 16), (.span 0 4 0 4 1, 16)]),
  ((12, 2, 5), .dual false 4 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [2, 2, 2, 2]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 2), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 2, 7), .dual false 4 [(.ordinary (.shifted [2, 2, 2, 2]), 1), (.ordinary (.box 2), 4), (.span 0 4 0 4 1, 4), (.span 1 12 3 9 2, 2)]),
  ((12, 2, 37), .dual false 8 [(.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.shifted [2, 2, 2, 2]), 2), (.ordinary (.strip 5), 2), (.ordinary (.box 2), 8), (.span 0 4 0 4 1, 8)]),
  ((12, 2, 133), .dual false 4 [(.ordinary (.shifted [2, 2, 2, 2]), 1), (.ordinary (.box 2), 4), (.span 0 4 0 4 1, 4), (.span 7 12 3 9 2, 2)]),
  ((12, 2, 165), .dual false 16 [(.ordinary (.shifted [5, 5, 5, 5]), 2), (.ordinary (.shifted [2, 2, 2, 7, 7]), 4), (.ordinary (.shifted [2, 2, 2, 2]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 7), 4), (.ordinary (.strip 5), 4), (.ordinary (.box 2), 16), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 1)]),
  ((12, 2, 2053), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.shifted [2, 2, 2, 2]), 2), (.ordinary (.strip 11), 2), (.ordinary (.box 2), 8), (.span 0 4 0 4 1, 8)]),
  ((12, 2, 2055), .dual false 16 [(.ordinary (.shifted [11, 11, 11, 11]), 2), (.ordinary (.shifted [2, 2, 2, 2]), 1), (.ordinary (.shifted [1, 1, 2, 2, 2]), 4), (.ordinary (.onset 0), 2), (.ordinary (.strip 11), 4), (.ordinary (.box 2), 16), (.ordinary (.strip 1), 4), (.span 0 4 0 4 1, 12), (.ordinary (.strip 0), 1)]),
  ((12, 2, 2085), .dual false 8 [(.ordinary (.shifted [11, 11, 11, 11]), 1), (.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.shifted [2, 2, 2, 2]), 2), (.ordinary (.strip 11), 2), (.ordinary (.strip 5), 2), (.ordinary (.box 2), 8), (.span 0 4 0 4 1, 8)]),
  ((12, 5, 33), .dual false 2 [(.ordinary (.closure [5, 5]), 1), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 5, 41), .dual false 12 [(.ordinary (.closure [5, 5]), 5), (.ordinary (.shifted [3, 3, 3, 5]), 2), (.ordinary (.onset 0), 2), (.ordinary (.box 5), 12), (.ordinary (.strip 3), 3), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 5, 97), .dual false 12 [(.ordinary (.closure [5, 6]), 4), (.ordinary (.shifted [5, 5, 5, 5, 6]), 2), (.ordinary (.onset 0), 2), (.ordinary (.strip 6), 3), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 8), (.ordinary (.strip 0), 1)]),
  ((12, 5, 289), .dual false 2 [(.ordinary (.shifted [5, 5, 8, 8]), 1), (.ordinary (.strip 8), 1), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((12, 5, 1057), .dual false 2 [(.span 0 4 0 4 1, 2), (.span 5 12 3 9 2, 1), (.span 10 6 2 2 1, 2)]),
  ((12, 5, 1065), .dual false 4 [(.ordinary (.shifted [3, 3, 10, 10]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 10), 1), (.ordinary (.strip 3), 1), (.ordinary (.strip 0), 1), (.span 5 12 4 9 2, 2)]),
  ((12, 5, 2081), .dual false 4 [(.ordinary (.shifted [5, 11, 11, 11]), 1), (.ordinary (.shifted [5, 5, 5, 11]), 1), (.ordinary (.box 11), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((12, 5, 2337), .dual false 16 [(.ordinary (.shifted [5, 11, 11, 11]), 5), (.ordinary (.shifted [5, 5, 8, 8]), 4), (.ordinary (.shifted [5, 5, 5, 11]), 1), (.ordinary (.box 11), 16), (.ordinary (.strip 8), 4), (.ordinary (.box 5), 16), (.span 0 4 0 4 1, 16)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked12_0 : entries12_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
