module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 29, target 1, level 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 29 and target 1, level 0. -/
def certs29_1_l0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of level 0 pass the check. -/
theorem group29_1_l0 :
    Kernel.checkAll 29 1 11 180 1 90
      (Kernel.lps 29 1 6 false (Kernel.level 29 1 6 false 0))
      certs29_1_l0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
