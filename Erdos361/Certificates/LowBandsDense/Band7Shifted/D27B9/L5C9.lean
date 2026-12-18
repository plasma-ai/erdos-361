module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 3999 to 4565 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 3999 to 4565. -/
def certs27_9_l5c9 : List (List Branch) := [
]

/-- The certificates of level 5, parents 3999 to 4565 pass the check. -/
theorem group27_9_l5c9 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 3999).take 567).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c9 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
