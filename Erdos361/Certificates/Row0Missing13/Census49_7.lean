module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 49 and target 7

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 49 and target 7. -/
def census49_7_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 49 and target 7. -/
def census49_7 : List (List Action) := [census49_7_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 49 and target 7. -/
theorem census49_7_ok : CensusKernel.check 49 7 [] census49_7 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
