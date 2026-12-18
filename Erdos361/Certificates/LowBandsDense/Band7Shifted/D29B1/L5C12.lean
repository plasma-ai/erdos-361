module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 4788 to 5477 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 4788 to 5477. -/
def certs29_1_l5c12 : List (List Branch) := [
]

/-- The certificates of level 5, parents 4788 to 5477 pass the check. -/
theorem group29_1_l5c12 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 4788).take 690).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c12 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
