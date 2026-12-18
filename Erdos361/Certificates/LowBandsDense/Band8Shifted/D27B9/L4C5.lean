module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 27, target 9, level 4, parents 1882 to 2599 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 27 and target 9, level 4, parents 1882 to 2599. -/
def certs27_9_l4c5 : List (List Branch) := [
]

/-- The certificates of level 4, parents 1882 to 2599 pass the check. -/
theorem group27_9_l4c5 :
    Kernel.checkAll 27 9 11 180 1 90
      (Kernel.lps 27 9 6 false ((((Kernel.level 27 9 6 false 3).drop 1882).take 718).flatMap (Kernel.children 27 9 6 false)))
      certs27_9_l4c5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
