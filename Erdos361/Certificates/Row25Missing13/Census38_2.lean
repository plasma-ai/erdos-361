module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 38 and target 2

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 38 and target 2. -/
def census38_2_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 38 and target 2. -/
def census38_2 : List (List Action) := [census38_2_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 38 and target 2. -/
theorem census38_2_ok : CensusKernel.check 38 2 [] census38_2 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
