module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 25 and target 5

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 25 and target 5. -/
def census25_5_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 25 and target 5. -/
def census25_5_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(22, 17), (18, 18), (17, 22)],
  .pool [(23, 18), (21, 21), (18, 23)],
  .prefix [(19, 19)],
  .pool [(23, 21), (22, 22), (21, 23)],
  .prefix [(22, 22)] ]

/-- Level 2 of the census at order 25 and target 5. -/
def census25_5_2 : List Action := [
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(17, 1), (16, 16), (1, 17)],
  .pool [(22, 1), (17, 17), (1, 22)],
  .pool [(22, 1), (19, 19), (1, 22)],
  .pool [(1, 1), (24, 21), (23, 22), (22, 23), (21, 24)],
  .pool [(1, 1), (23, 22), (22, 23)],
  .prefix [(1, 1)],
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .pool [(18, 2), (11, 9), (9, 11), (16, 16), (2, 18)],
  .pool [(18, 2), (2, 11), (12, 12), (16, 16), (11, 18)],
  .cosets,
  .cosets,
  .prefix [(2, 2)],
  .pool [(2, 2), (21, 18), (18, 21)],
  .prefix [(2, 2)],
  .pool [(22, 2), (21, 21), (2, 22)],
  .prefix [(2, 2)],
  .cosets,
  .cosets,
  .cosets,
  .grow .site,
  .pool [(18, 3), (11, 11), (17, 14), (3, 17), (14, 18)],
  .cosets,
  .pool [(23, 3), (18, 14), (17, 17), (3, 18), (14, 23)],
  .pool [(3, 3), (22, 16), (19, 17), (16, 19), (17, 22)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .cosets,
  .pool [(14, 4), (4, 7), (7, 21)],
  .cosets,
  .grow .site,
  .cosets,
  .pool [(24, 4), (14, 14), (21, 19), (19, 21), (4, 24)],
  .prefix [(4, 4)],
  .prefix [(4, 4)],
  .pool [(23, 4), (21, 21), (4, 23)],
  .site ]

/-- Level 3 of the census at order 25 and target 5. -/
def census25_5_3 : List Action := [
  .pool [(19, 1), (6, 6), (13, 7), (7, 13), (1, 19)],
  .pool [(21, 1), (16, 6), (11, 11), (6, 16), (1, 21)],
  .prefix [(13, 1), (6, 6), (1, 13)],
  .prefix [(16, 1), (6, 6), (1, 16)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .prefix [(11, 2), (7, 7), (2, 11)],
  .pool [(22, 2), (17, 7), (12, 12), (7, 17), (2, 22)],
  .prefix [(17, 2), (7, 7), (2, 17)],
  .prefix [(2, 2)],
  .prefix [(2, 2)],
  .pool [(23, 3), (18, 8), (13, 13), (8, 18), (3, 23)],
  .prefix [(3, 3)],
  .prefix [(18, 3), (8, 8), (3, 18)],
  .prefix [(3, 3)],
  .pool [(24, 4), (19, 9), (14, 14), (9, 19), (4, 24)],
  .prefix [(4, 4)],
  .prefix [(19, 4), (9, 9), (4, 19)],
  .prefix [(4, 4)] ]

/-- The levels of the census at order 25 and target 5. -/
def census25_5 : List (List Action) := [census25_5_0, census25_5_1, census25_5_2, census25_5_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 25 and target 5. -/
theorem census25_5_ok : CensusKernel.check 25 5 [] census25_5 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
