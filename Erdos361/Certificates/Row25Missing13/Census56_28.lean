module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 56 and target 28

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 56 and target 28. -/
def census56_28_0 : List Action := [
  .cosets ]

/-- The levels of the census at order 56 and target 28. -/
def census56_28 : List (List Action) := [census56_28_0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 56 and target 28. -/
theorem census56_28_ok : CensusKernel.check 56 28 [] census56_28 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
