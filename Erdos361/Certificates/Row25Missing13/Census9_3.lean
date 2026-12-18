module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 9 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 9 and target 3. -/
def census9_3_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 9 and target 3. -/
def census9_3_1 : List Action := [
  .grow (.width 1 5),
  .grow (.width 4 5),
  .grow (.width 7 5) ]

/-- The levels of the census at order 9 and target 3. -/
def census9_3 : List (List Action) := [census9_3_0, census9_3_1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 9 and target 3. -/
theorem census9_3_ok : CensusKernel.check 9 3 [5] census9_3 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
