module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 25, target 5, level 4, parents 1750 to 2023 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 25 and target 5, level 4, parents 1750 to 2023. -/
def certs25_5_l4c4 : List (List Branch) := [
]

/-- The certificates of level 4, parents 1750 to 2023 pass the check. -/
theorem group25_5_l4c4 :
    Kernel.checkAll 25 5 5 72 1 72
      (Kernel.lps 25 5 5 false ((((Kernel.level 25 5 5 false 3).drop 1750).take 274).flatMap (Kernel.children 25 5 5 false)))
      certs25_5_l4c4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
