module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 3, level 5, parents 14401 to 14949 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 3, level 5, parents 14401 to 14949. -/
def certs27_3_l5c26 : List (List Branch) := [
]

/-- The certificates of level 5, parents 14401 to 14949 pass the check. -/
theorem group27_3_l5c26 :
    Kernel.checkAll 27 3 5 72 1 72
      (Kernel.lps 27 3 5 false ((((Kernel.level 27 3 5 false 4).drop 14401).take 549).flatMap (Kernel.children 27 3 5 false)))
      certs27_3_l5c26 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
