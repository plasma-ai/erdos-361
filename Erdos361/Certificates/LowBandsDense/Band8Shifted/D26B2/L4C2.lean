module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 26, target 2, level 4, parents 670 to 1072 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 26 and target 2, level 4, parents 670 to 1072. -/
def certs26_2_l4c2 : List (List Branch) := [
]

/-- The certificates of level 4, parents 670 to 1072 pass the check. -/
theorem group26_2_l4c2 :
    Kernel.checkAll 26 2 11 180 1 90
      (Kernel.lps 26 2 6 false ((((Kernel.level 26 2 6 false 3).drop 670).take 403).flatMap (Kernel.children 26 2 6 false)))
      certs26_2_l4c2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
