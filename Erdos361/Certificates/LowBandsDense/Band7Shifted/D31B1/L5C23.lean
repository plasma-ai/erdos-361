module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 8759 to 9242 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 8759 to 9242. -/
def certs31_1_l5c23 : List (List Branch) := [
]

/-- The certificates of level 5, parents 8759 to 9242 pass the check. -/
theorem group31_1_l5c23 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 8759).take 484).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c23 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
