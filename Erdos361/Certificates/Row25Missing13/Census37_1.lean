module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 37 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 37 and target 1. -/
def census37_1_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 37 and target 1. -/
def census37_1 : List (List Action) := [census37_1_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 37 and target 1. -/
theorem census37_1_ok : CensusKernel.check 37 1 [] census37_1 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
