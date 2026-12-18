module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 16 and target 8

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 16 and target 8. -/
def census16_8_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 16 and target 8. -/
def census16_8_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .site,
  .site,
  .site ]

/-- Level 2 of the census at order 16 and target 8. -/
def census16_8_2 : List Action := [
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .prefix [(7, 7)],
  .prefix [(7, 7)] ]

/-- The levels of the census at order 16 and target 8. -/
def census16_8 : List (List Action) := [census16_8_0, census16_8_1, census16_8_2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 16 and target 8. -/
theorem census16_8_ok : CensusKernel.check 16 8 [] census16_8 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
