module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 26 and target 2

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 26 and target 2. -/
def census26_2_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 26 and target 2. -/
def census26_2 : List (List Action) := [census26_2_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 26 and target 2. -/
theorem census26_2_ok : CensusKernel.check 26 2 [] census26_2 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
