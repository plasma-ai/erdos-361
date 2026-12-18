module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 16 and target 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 16 and target 4. -/
def census16_4_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 16 and target 4. -/
def census16_4_1 : List Action := [
  .grow .site,
  .pool [(11, 6), (6, 11)],
  .grow .site,
  .grow .site,
  .site,
  .pool [(15, 14), (14, 15)] ]

/-- Level 2 of the census at order 16 and target 4. -/
def census16_4_2 : List Action := [
  .prefix [(6, 3), (3, 6)],
  .prefix [(8, 3), (3, 8)],
  .prefix [(8, 7), (7, 8)],
  .prefix [(14, 7), (7, 14)],
  .prefix [(11, 8), (8, 11)],
  .prefix [(15, 8), (8, 15)] ]

/-- The levels of the census at order 16 and target 4. -/
def census16_4 : List (List Action) := [census16_4_0, census16_4_1, census16_4_2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 16 and target 4. -/
theorem census16_4_ok : CensusKernel.check 16 4 [] census16_4 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
