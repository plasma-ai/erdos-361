module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 32, part 1. -/
def entries32_1 : List Entry := [
  ((32, 4, 16, 1386300065), some (.dual false 4 [(.shifted [21, 23, 28, 28], 2), (.shifted [14, 28, 28, 30], 2), (.shifted [9, 9, 25, 25], 1), (.shifted [5, 7, 28, 28], 2), (.strip 30, 1), (.strip 28, 1), (.strip 25, 1), (.strip 23, 1), (.strip 21, 1), (.strip 14, 1), (.strip 9, 1), (.strip 7, 1), (.strip 5, 1), (.coarse 16 0, 1)])),
  ((32, 4, 16, 555821345), some (.dual false 40 [(.zeroOnset, 12), (.shifted [21, 21, 29, 29], 10), (.shifted [11, 11, 11, 11, 24], 4), (.closure [8, 11], 4), (.shifted [5, 5, 13, 13], 10), (.upper (.onset 0), 12), (.strip 29, 10), (.box 24, 4), (.strip 21, 10), (.strip 13, 10), (.strip 11, 10), (.box 8, 4), (.coarse 16 8, 9), (.strip 5, 10), (.coarse 16 0, 10)])),
  ((32, 4, 16, 556343585), some (.dual false 40 [(.zeroOnset, 12), (.shifted [21, 21, 29, 29], 10), (.shifted [19, 19, 19, 19, 24], 4), (.closure [8, 19], 4), (.shifted [5, 5, 13, 13], 10), (.upper (.onset 0), 12), (.strip 29, 10), (.box 24, 4), (.strip 21, 10), (.strip 19, 10), (.strip 13, 10), (.box 8, 4), (.coarse 16 8, 9), (.strip 5, 10), (.coarse 16 0, 10)])),
  ((32, 4, 16, 690037025), some (.dual false 40 [(.zeroOnset, 12), (.shifted [24, 27, 27, 27, 27], 4), (.shifted [21, 21, 29, 29], 10), (.closure [8, 27], 4), (.shifted [5, 5, 13, 13], 10), (.upper (.onset 0), 12), (.strip 29, 10), (.strip 27, 10), (.box 24, 4), (.strip 21, 10), (.strip 13, 10), (.box 8, 4), (.coarse 16 8, 9), (.strip 5, 10), (.coarse 16 0, 10)])),
  ((32, 4, 23, 277366307), some (.dual false 180 [(.closure [14, 28], 35), (.onset 23, 52), (.shifted [10, 28, 28, 28, 28, 28], 11), (.shifted [10, 19, 19, 19, 19], 50), (.closure [5, 14], 145), (.shifted [5, 5, 5, 5, 5, 5, 5, 19], 5), (.shifted [1, 1, 1, 19], 30), (.strip 28, 45), (.box 23, 52), (.strip 19, 45), (.box 14, 180), (.pair 10 23, 128), (.strip 10, 13), (.box 5, 180), (.strip 1, 45), (.pair 0 9, 180)])),
  ((32, 4, 26, 614474913), some (.dual false 32 [(.shifted [10, 21, 23, 26], 2), (.shifted [7, 21, 23, 29], 14), (.shifted [5, 23, 23, 29], 2), (.shifted [5, 7, 13, 23], 16), (.shifted [5, 7, 10, 26], 2), (.onset 0, 16), (.strip 29, 8), (.box 26, 4), (.box 23, 32), (.strip 21, 8), (.strip 13, 8), (.box 10, 4), (.coarseAbsent 16 10, 7), (.box 7, 32), (.box 5, 8), (.strip 5, 6), (.strip 0, 8)])),
  ((32, 4, 26, 2753602593), some (.dual false 32 [(.shifted [21, 29, 31, 31], 1), (.shifted [15, 15, 21, 29], 15), (.shifted [13, 15, 26, 26], 2), (.shifted [10, 10, 29, 31], 2), (.shifted [5, 13, 31, 31], 16), (.onset 0, 16), (.box 31, 32), (.box 29, 4), (.strip 29, 7), (.box 26, 4), (.strip 21, 8), (.box 15, 32), (.box 13, 4), (.strip 13, 7), (.box 10, 4), (.coarseAbsent 16 10, 7), (.strip 5, 8), (.strip 0, 8)])),
  ((32, 4, 31, 4261412867), some (.dual false 3780 [(.closure [28, 30], 10), (.onset 31, 1092), (.shifted [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30], 290), (.shifted [27, 29, 29, 29, 29, 29, 29, 29], 540), (.shifted [26, 28, 28, 28, 28, 28], 376), (.shifted [26, 27, 27, 27, 27], 180), (.shifted [25, 25, 25, 27], 630), (.box 31, 1092), (.box 30, 3780), (.box 29, 3780), (.strip 28, 945), (.strip 27, 945), (.pair 26 31, 2688), (.strip 26, 273), (.strip 25, 945), (.pair 0 1, 3780)])),
  ((32, 16, 0, 34472463), some (.dual false 16 [(.shifted [17, 19, 19, 25], 3), (.shifted [3, 9, 18, 18], 4), (.shifted [3, 9, 17, 19], 4), (.shifted [3, 3, 17, 25], 1), (.shifted [2, 2, 19, 25], 4), (.shifted [1, 3, 19, 25], 2), (.onset 0, 4), (.box 25, 4), (.strip 25, 3), (.box 19, 16), (.strip 18, 4), (.strip 17, 4), (.strip 9, 4), (.box 3, 8), (.strip 3, 2), (.strip 2, 4), (.strip 1, 1), (.box 0, 4), (.pair 0 1, 12)])),
  ((32, 16, 0, 168167943), some (.dual false 16 [(.shifted [11, 17, 25, 27], 2), (.shifted [9, 17, 27, 27], 5), (.shifted [9, 11, 11, 17], 3), (.shifted [1, 11, 18, 18], 4), (.shifted [1, 2, 2, 11], 4), (.onset 0, 4), (.box 27, 8), (.strip 27, 2), (.strip 25, 1), (.strip 18, 4), (.box 17, 4), (.strip 17, 3), (.box 11, 16), (.strip 9, 4), (.strip 2, 4), (.strip 1, 4), (.box 0, 4), (.pair 0 25, 12)])),
  ((32, 16, 0, 139069515), some (.dual false 16 [(.shifted [17, 17, 19, 27], 2), (.shifted [6, 6, 17, 19], 2), (.shifted [3, 11, 17, 17], 2), (.shifted [1, 11, 17, 19], 6), (.shifted [1, 3, 22, 22], 4), (.shifted [1, 3, 6, 6], 2), (.onset 0, 4), (.strip 27, 1), (.strip 22, 4), (.box 19, 4), (.strip 19, 3), (.box 17, 16), (.strip 11, 4), (.strip 6, 4), (.strip 3, 4), (.box 1, 8), (.strip 1, 2), (.box 0, 4), (.pair 0 27, 12)])),
  ((32, 16, 0, 168430091), some (.dual false 4 [(.shifted [11, 17, 25, 27], 1), (.shifted [9, 9, 11, 19], 1), (.shifted [3, 3, 17, 25], 1), (.shifted [1, 1, 19, 27], 1), (.onset 0, 4), (.strip 27, 1), (.strip 25, 1), (.strip 19, 1), (.strip 17, 1), (.strip 11, 1), (.strip 9, 1), (.strip 3, 1), (.strip 1, 1), (.box 0, 4)])),
  ((32, 16, 0, 172493385), some (.dual false 16 [(.shifted [11, 22, 22, 25], 2), (.shifted [9, 22, 22, 27], 2), (.shifted [9, 9, 11, 19], 2), (.shifted [6, 6, 11, 25], 4), (.shifted [3, 25, 25, 27], 5), (.shifted [3, 9, 9, 27], 3), (.onset 0, 4), (.box 27, 4), (.strip 27, 3), (.box 25, 16), (.strip 22, 4), (.strip 19, 1), (.strip 11, 4), (.box 9, 8), (.strip 9, 2), (.strip 6, 4), (.strip 3, 4), (.box 0, 4), (.pair 0 19, 12)])),
  ((32, 16, 0, 614474913), some (.dual false 16 [(.shifted [13, 21, 23, 23], 6), (.shifted [7, 21, 26, 26], 1), (.shifted [7, 10, 10, 21], 1), (.shifted [7, 7, 13, 21], 2), (.shifted [5, 23, 23, 29], 2), (.shifted [5, 7, 10, 26], 6), (.onset 0, 4), (.strip 29, 1), (.strip 26, 4), (.box 23, 16), (.box 21, 4), (.strip 21, 3), (.strip 13, 4), (.strip 10, 4), (.box 7, 8), (.strip 7, 2), (.strip 5, 4), (.box 0, 4), (.pair 0 29, 12)])),
  ((32, 16, 0, 2694881441), some (.dual false 4 [(.shifted [21, 29, 31, 31], 1), (.shifted [7, 13, 13, 15], 1), (.shifted [5, 23, 23, 29], 1), (.shifted [5, 7, 15, 21], 1), (.onset 0, 4), (.strip 31, 1), (.strip 29, 1), (.strip 23, 1), (.strip 21, 1), (.strip 15, 1), (.strip 13, 1), (.strip 7, 1), (.strip 5, 1), (.box 0, 4)])),
  ((32, 16, 0, 3231760545), some (.dual false 16 [(.shifted [21, 30, 30, 31], 4), (.shifted [15, 21, 21, 23], 6), (.shifted [5, 14, 14, 15], 4), (.shifted [5, 5, 7, 31], 4), (.onset 0, 4), (.strip 31, 4), (.strip 30, 4), (.strip 23, 3), (.box 21, 16), (.box 15, 4), (.strip 15, 3), (.strip 14, 4), (.strip 7, 2), (.box 5, 8), (.strip 5, 2), (.box 0, 4), (.pair 0 23, 4), (.pair 0 7, 8)])),
  ((32, 16, 0, 2753602593), some (.dual false 16 [(.shifted [26, 26, 29, 31], 2), (.shifted [21, 29, 31, 31], 5), (.shifted [15, 15, 21, 29], 3), (.shifted [13, 15, 26, 26], 2), (.shifted [10, 10, 13, 15], 4), (.shifted [5, 13, 31, 31], 2), (.onset 0, 4), (.box 31, 16), (.box 29, 4), (.strip 29, 3), (.strip 26, 4), (.strip 21, 4), (.box 15, 8), (.strip 15, 2), (.strip 13, 4), (.strip 10, 4), (.strip 5, 1), (.box 0, 4), (.pair 0 5, 12)])),
  ((32, 16, 0, 3766542465), some (.dual false 16 [(.shifted [23, 29, 29, 31], 2), (.shifted [14, 14, 23, 29], 2), (.shifted [13, 15, 23, 29], 6), (.shifted [7, 15, 29, 29], 2), (.shifted [7, 13, 30, 30], 4), (.shifted [7, 13, 14, 14], 2), (.onset 0, 4), (.strip 31, 1), (.strip 30, 4), (.box 29, 16), (.box 23, 4), (.strip 23, 3), (.strip 15, 4), (.strip 14, 4), (.box 13, 8), (.strip 13, 2), (.strip 7, 4), (.box 0, 4), (.pair 0 31, 12)])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 32, part 1, pass the exact check. -/
theorem checked32_1 : entries32_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
