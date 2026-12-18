module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 0. -/
def certs27_9_l0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of level 0 pass the check. -/
theorem group27_9_l0 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false (Kernel.level 27 9 5 false 0))
      certs27_9_l0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
