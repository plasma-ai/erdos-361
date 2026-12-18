module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 0. -/
def certs31_1_l0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of level 0 pass the check. -/
theorem group31_1_l0 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false (Kernel.level 31 1 5 false 0))
      certs31_1_l0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
