module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 18901 to 19875 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 18901 to 19875. -/
def certs29_1_l5c38 : List (List Branch) := [
]

/-- The certificates of level 5, parents 18901 to 19875 pass the check. -/
theorem group29_1_l5c38 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 18901).take 975).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c38 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
