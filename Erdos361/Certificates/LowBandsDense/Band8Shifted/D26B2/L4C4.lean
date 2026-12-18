module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 26, target 2, level 4, parents 1540 to 2190 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 26 and target 2, level 4, parents 1540 to 2190. -/
def certs26_2_l4c4 : List (List Branch) := [
]

/-- The certificates of level 4, parents 1540 to 2190 pass the check. -/
theorem group26_2_l4c4 :
    Kernel.checkAll 26 2 11 180 1 90
      (Kernel.lps 26 2 6 false ((((Kernel.level 26 2 6 false 3).drop 1540).take 651).flatMap (Kernel.children 26 2 6 false)))
      certs26_2_l4c4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
