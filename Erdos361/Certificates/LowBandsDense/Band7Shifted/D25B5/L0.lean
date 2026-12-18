module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 25, target 5, level 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 25 and target 5, level 0. -/
def certs25_5_l0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of level 0 pass the check. -/
theorem group25_5_l0 :
    Kernel.checkAll 25 5 5 72 1 72
      (Kernel.lps 25 5 5 false (Kernel.level 25 5 5 false 0))
      certs25_5_l0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
