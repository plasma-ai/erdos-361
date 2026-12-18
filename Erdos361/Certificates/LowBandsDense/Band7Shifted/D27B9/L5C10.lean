module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 4566 to 4974 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 4566 to 4974. -/
def certs27_9_l5c10 : List (List Branch) := [
]

/-- The certificates of level 5, parents 4566 to 4974 pass the check. -/
theorem group27_9_l5c10 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 4566).take 409).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c10 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
