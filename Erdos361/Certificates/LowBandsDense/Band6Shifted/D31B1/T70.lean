module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 70 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 70. -/
def certs31_1_t70 : List (List Branch) := [
]

/-- The certificates of piece 70 pass the check: the supports grown from `[3, 7, 8]`, `[3, 7, 9]`. -/
theorem piece31_1_t70 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 28 [[3, 7, 8], [3, 7, 9]]))
      certs31_1_t70 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
