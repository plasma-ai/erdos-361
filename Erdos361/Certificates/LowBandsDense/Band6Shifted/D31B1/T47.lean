module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 47 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 47. -/
def certs31_1_t47 : List (List Branch) := [
]

/-- The certificates of piece 47 pass the check: the supports grown from `[2, 9, 10]`. -/
theorem piece31_1_t47 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 28 [[2, 9, 10]]))
      certs31_1_t47 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
