module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 13405 to 14400 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 13405 to 14400. -/
def certs27_9_l5c25 : List (List Branch) := [
]

/-- The certificates of level 5, parents 13405 to 14400 pass the check. -/
theorem group27_9_l5c25 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 13405).take 996).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c25 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
