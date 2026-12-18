module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 26, target 2, level 4, parents 2191 to 2299 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 26 and target 2, level 4, parents 2191 to 2299. -/
def certs26_2_l4c5 : List (List Branch) := [
]

/-- The certificates of level 4, parents 2191 to 2299 pass the check. -/
theorem group26_2_l4c5 :
    Kernel.checkAll 26 2 11 180 1 90
      (Kernel.lps 26 2 6 false ((((Kernel.level 26 2 6 false 3).drop 2191).take 109).flatMap (Kernel.children 26 2 6 false)))
      certs26_2_l4c5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
