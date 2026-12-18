module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker

/-! # Exact Band 5 dividing duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

def entries16_4 : List Entry := [
  ((16, 5, 8353), .dual false 12 [(.ordinary (.shifted [5, 7, 13, 13]), 6), (.ordinary (.shifted [5, 5, 5, 7]), 2), (.ordinary (.box 13), 12), (.ordinary (.strip 7), 3), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 5, 9249), .dual false 1 [(.ordinary (.shifted [5, 10, 10, 13]), 1), (.ordinary (.box 13), 1), (.ordinary (.strip 10), 1), (.ordinary (.box 5), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 5, 9505), .dual false 4 [(.ordinary (.shifted [8, 10, 10, 10]), 2), (.ordinary (.shifted [5, 10, 10, 13]), 4), (.ordinary (.box 13), 4), (.ordinary (.strip 10), 5), (.ordinary (.strip 8), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 16417), .dual false 2 [(.ordinary (.zeroOnset), 1), (.ordinary (.shifted [5, 5, 14, 14]), 1), (.ordinary (.upper (.onset 0)), 1), (.ordinary (.box 14), 2), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 5, 16545), .dual false 12 [(.ordinary (.shifted [5, 5, 5, 7]), 4), (.ordinary (.box 7), 4), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12), (.span 7 16 4 43 8, 1), (.span 14 8 2 11 4, 3)]),
  ((16, 5, 16929), .dual false 12 [(.ordinary (.shifted [9, 9, 9, 9, 9, 9]), 1), (.ordinary (.shifted [5, 5, 14, 14]), 6), (.ordinary (.box 14), 12), (.ordinary (.strip 9), 3), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 5, 17057), .dual false 60 [(.ordinary (.closure [7, 7, 7]), 3), (.ordinary (.shifted [9, 9, 9, 9, 9, 9]), 5), (.ordinary (.shifted [5, 5, 5, 7]), 21), (.ordinary (.onset 0), 8), (.ordinary (.strip 9), 15), (.ordinary (.strip 7), 15), (.ordinary (.box 5), 60), (.span 0 4 0 4 1, 44), (.ordinary (.strip 0), 4), (.span 14 8 2 11 4, 15)]),
  ((16, 5, 24609), .dual false 2 [(.ordinary (.shifted [13, 13, 14, 14]), 1), (.ordinary (.shifted [5, 5, 14, 14]), 1), (.ordinary (.box 14), 4), (.ordinary (.box 13), 2), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2)]),
  ((16, 5, 24737), .dual false 4 [(.ordinary (.shifted [5, 7, 13, 13]), 2), (.ordinary (.shifted [5, 5, 14, 14]), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 13), 4), (.ordinary (.strip 7), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 32801), .dual false 4 [(.ordinary (.closure [5, 5]), 1), (.ordinary (.shifted [5, 5, 15, 15, 15, 15]), 1), (.ordinary (.box 15), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 32817), .dual false 4 [(.ordinary (.closure [5, 5]), 2), (.ordinary (.shifted [4, 4, 15, 15]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 15), 1), (.ordinary (.box 5), 4), (.ordinary (.strip 4), 1), (.ordinary (.strip 0), 1)]),
  ((16, 5, 33313), .dual false 4 [(.ordinary (.shifted [5, 9, 9, 15]), 2), (.ordinary (.closure [5, 5]), 1), (.ordinary (.strip 15), 1), (.ordinary (.strip 9), 1), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 5, 33825), .dual false 4 [(.ordinary (.pair 5 15), 4), (.span 0 4 0 4 1, 4), (.span 10 8 2 11 4, 1)]),
  ((16, 5, 33841), .dual false 88 [(.ordinary (.closure [10, 10]), 5), (.ordinary (.shifted [10, 15, 15, 15, 15]), 11), (.ordinary (.shifted [4, 4, 4, 10]), 23), (.ordinary (.onset 0), 44), (.ordinary (.strip 15), 22), (.ordinary (.strip 10), 22), (.ordinary (.box 4), 40), (.ordinary (.strip 4), 12), (.ordinary (.strip 0), 22), (.span 5 16 5 43 8, 11)]),
  ((16, 5, 34337), .dual false 4 [(.ordinary (.shifted [9, 9, 10, 10]), 1), (.ordinary (.shifted [5, 9, 9, 15]), 2), (.ordinary (.strip 15), 1), (.ordinary (.strip 10), 1), (.ordinary (.strip 9), 1), (.ordinary (.box 5), 2), (.span 0 4 0 4 1, 2), (.ordinary (.pair 0 5), 2)]),
  ((16, 5, 40993), .dual false 12 [(.ordinary (.shifted [13, 13, 13, 15]), 2), (.ordinary (.shifted [5, 5, 13, 15]), 6), (.ordinary (.strip 15), 3), (.ordinary (.box 13), 12), (.ordinary (.box 5), 12), (.span 0 4 0 4 1, 12)]),
  ((16, 5, 49185), .dual false 8 [(.ordinary (.closure [15, 15]), 2), (.ordinary (.shifted [5, 5, 14, 14]), 4), (.ordinary (.strip 15), 2), (.ordinary (.box 14), 4), (.ordinary (.strip 14), 1), (.ordinary (.box 5), 8), (.span 0 4 0 4 1, 8)]),
  ((16, 5, 57377), .dual false 4 [(.ordinary (.shifted [13, 13, 14, 14]), 1), (.ordinary (.shifted [5, 5, 13, 15]), 2), (.ordinary (.strip 15), 1), (.ordinary (.strip 14), 1), (.ordinary (.box 13), 4), (.ordinary (.box 5), 4), (.span 0 4 0 4 1, 4)]),
  ((16, 6, 65), .dual false 4 [(.span 0 4 0 4 1, 4), (.span 6 8 2 11 4, 1)]),
  ((16, 6, 67), .dual false 4 [(.ordinary (.shifted [1, 1, 1, 1]), 1), (.ordinary (.box 1), 4), (.span 0 4 0 4 1, 4), (.span 6 8 2 11 4, 1)]),
  ((16, 6, 73), .dual false 1 [(.ordinary (.pair 3 6), 1), (.span 0 4 0 4 1, 1)]),
  ((16, 6, 97), .dual false 8 [(.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.onset 0), 2), (.ordinary (.strip 5), 2), (.span 0 4 0 4 1, 4), (.ordinary (.strip 0), 1), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 99), .dual false 8 [(.ordinary (.shifted [5, 5, 5, 5]), 1), (.ordinary (.shifted [1, 1, 1, 1]), 2), (.ordinary (.strip 5), 2), (.ordinary (.box 1), 8), (.span 0 4 0 4 1, 8), (.span 6 8 2 11 4, 2)]),
  ((16, 6, 105), .dual false 4 [(.ordinary (.shifted [3, 5, 6, 6]), 2), (.ordinary (.box 6), 4), (.ordinary (.strip 5), 1), (.ordinary (.strip 3), 1), (.span 0 4 0 4 1, 4)]),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked16_4 : entries16_4.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Dividing
