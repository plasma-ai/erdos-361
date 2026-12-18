module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 57 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 57 and target 3. -/
def census57_3_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 57 and target 3. -/
def census57_3 : List (List Action) := [census57_3_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 57 and target 3. -/
theorem census57_3_ok : CensusKernel.check 57 3 [] census57_3 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
