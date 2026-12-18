module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 18 and target 6

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 18 and target 6. -/
def census18_6_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 18 and target 6. -/
def census18_6_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .cosets,
  .pool [(17, 10), (13, 13), (10, 17)],
  .pool [(17, 11), (16, 16), (11, 17)],
  .site,
  .prefix [(16, 16)] ]

/-- Level 2 of the census at order 18 and target 6. -/
def census18_6_2 : List Action := [
  .pool [(13, 1), (7, 7), (1, 13)],
  .grow (.matching [(1, 1)]),
  .pool [(1, 1), (17, 10), (10, 17)],
  .prefix [(1, 1)],
  .pool [(1, 1), (17, 16), (16, 17)],
  .prefix [(1, 1)],
  .pool [(13, 4), (5, 5), (4, 13)],
  .pool [(11, 4), (7, 7), (4, 11)],
  .grow (.matching [(4, 4)]),
  .prefix [(4, 4)],
  .prefix [(4, 4)],
  .pool [(10, 5), (5, 10), (13, 13)],
  .pool [(17, 5), (11, 11), (5, 17)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .grow (.matching [(7, 7)]),
  .pool [(16, 7), (11, 11), (7, 16)],
  .prefix [(7, 7)],
  .prefix [(7, 7)] ]

/-- Level 3 of the census at order 18 and target 6. -/
def census18_6_3 : List Action := [
  .grow (.period 9),
  .grow (.period 9),
  .grow (.period 9) ]

/-- The levels of the census at order 18 and target 6. -/
def census18_6 : List (List Action) := [census18_6_0, census18_6_1, census18_6_2, census18_6_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 18 and target 6. -/
theorem census18_6_ok : CensusKernel.check 18 6 [] census18_6 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
