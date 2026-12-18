module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-nine top supports, order 16, target 8 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band9Top

/-- The branch certificates of order 16 and target 8. -/
def certs16_8 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of order 16 and target 8 pass the check. -/
theorem check16_8 : Kernel.check 16 8 9 true 3 55 1 110 certs16_8 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band9Top
