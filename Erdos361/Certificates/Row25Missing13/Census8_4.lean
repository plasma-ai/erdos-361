module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 8 and target 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 8 and target 4. -/
def census8_4_0 : List Action := [
  .site ]

/-- The levels of the census at order 8 and target 4. -/
def census8_4 : List (List Action) := [census8_4_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 8 and target 4. -/
theorem census8_4_ok : CensusKernel.check 8 4 [] census8_4 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
