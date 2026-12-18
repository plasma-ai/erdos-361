module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 3, level 5, parents 9320 to 9931 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 3, level 5, parents 9320 to 9931. -/
def certs27_3_l5c19 : List (List Branch) := [
]

/-- The certificates of level 5, parents 9320 to 9931 pass the check. -/
theorem group27_3_l5c19 :
    Kernel.checkAll 27 3 5 72 1 72
      (Kernel.lps 27 3 5 false ((((Kernel.level 27 3 5 false 4).drop 9320).take 612).flatMap (Kernel.children 27 3 5 false)))
      certs27_3_l5c19 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
