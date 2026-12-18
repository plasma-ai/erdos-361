module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 24 and target 12

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 24 and target 12. -/
def census24_12_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 24 and target 12. -/
def census24_12_1 : List Action := [
  .grow .site,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(22, 13), (19, 14), (16, 16), (14, 19), (13, 22)],
  .prefix [(14, 14)],
  .pool [(19, 16), (17, 17), (16, 19)],
  .prefix [(17, 17)],
  .site ]

/-- Level 2 of the census at order 24 and target 12. -/
def census24_12_2 : List Action := [
  .cosets,
  .grow .site,
  .pool [(13, 1), (23, 8), (16, 13), (1, 16), (8, 23)],
  .pool [(19, 1), (16, 13), (14, 14), (13, 16), (1, 19)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .site,
  .prefix [(1, 1)],
  .cosets,
  .cosets,
  .pool [(23, 5), (17, 11), (16, 16), (11, 17), (5, 23)],
  .prefix [(5, 5)],
  .pool [(17, 5), (16, 16), (5, 17)],
  .pool [(22, 5), (17, 17), (5, 22)],
  .site,
  .prefix [(5, 5)] ]

/-- Level 3 of the census at order 24 and target 12. -/
def census24_12_3 : List Action := [
  .prefix [(8, 1), (7, 7), (1, 8)],
  .prefix [(13, 1), (7, 7), (1, 13)],
  .prefix [(1, 1)],
  .prefix [(1, 1)] ]

/-- The levels of the census at order 24 and target 12. -/
def census24_12 : List (List Action) := [census24_12_0, census24_12_1, census24_12_2, census24_12_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 24 and target 12. -/
theorem census24_12_ok : CensusKernel.check 24 12 [] census24_12 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
