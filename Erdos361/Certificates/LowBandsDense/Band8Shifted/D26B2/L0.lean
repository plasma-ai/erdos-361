module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 26, target 2, level 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 26 and target 2, level 0. -/
def certs26_2_l0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of level 0 pass the check. -/
theorem group26_2_l0 :
    Kernel.checkAll 26 2 11 180 1 90
      (Kernel.lps 26 2 6 false (Kernel.level 26 2 6 false 0))
      certs26_2_l0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
