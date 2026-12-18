module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 24 and target 12

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 24 and target 12. -/
def census24_12_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 24 and target 12. -/
def census24_12_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .pool [(17, 14), (14, 17)],
  .pool [(23, 16), (19, 17), (17, 19), (16, 23)],
  .pool [(22, 17), (17, 22)],
  .site ]

/-- Level 2 of the census at order 24 and target 12. -/
def census24_12_2 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .prefix [(14, 1), (1, 14)],
  .prefix [(16, 1), (1, 16)],
  .site,
  .prefix [(1, 1), (22, 22)],
  .grow .site,
  .pool [(13, 2), (22, 11), (2, 13), (11, 22)],
  .pool [(2, 2), (22, 13), (14, 14), (13, 22)],
  .prefix [(14, 2), (2, 14)],
  .site,
  .prefix [(2, 2), (22, 22)],
  .grow .site,
  .grow .site,
  .grow .site,
  .prefix [(5, 5), (14, 14)],
  .pool [(16, 5), (19, 16), (5, 17), (17, 19)],
  .pool [(23, 5), (22, 17), (17, 22), (5, 23)],
  .site,
  .prefix [(22, 5), (5, 22)],
  .grow .site,
  .pool [(14, 7), (17, 10), (7, 14), (10, 17)],
  .pool [(19, 7), (14, 13), (13, 14), (7, 19)],
  .pool [(19, 7), (14, 14), (17, 17), (7, 19)],
  .pool [(19, 7), (7, 16), (17, 17), (16, 19)],
  .site,
  .grow .site,
  .pool [(19, 8), (16, 13), (13, 16), (8, 19)],
  .grow .site,
  .prefix [(17, 8), (8, 17)],
  .site,
  .grow .site,
  .pool [(19, 10), (17, 14), (14, 17), (10, 19)],
  .prefix [(17, 10), (10, 17)],
  .site,
  .prefix [(22, 10), (10, 22)],
  .pool [(22, 11), (16, 13), (13, 16), (11, 22)],
  .prefix [(16, 11), (11, 16)],
  .pool [(23, 11), (22, 17), (17, 22), (11, 23)],
  .prefix [(22, 11), (11, 22)],
  .site,
  .prefix [(16, 13), (13, 16)],
  .site ]

/-- Level 3 of the census at order 24 and target 12. -/
def census24_12_3 : List Action := [
  .pool [(14, 1), (13, 2), (2, 13), (1, 14)],
  .prefix [(2, 1), (1, 2)],
  .prefix [(2, 1), (1, 2)],
  .pool [(2, 1), (1, 2), (23, 22), (22, 23)],
  .prefix [(2, 1), (1, 2)],
  .pool [(16, 1), (8, 7), (7, 8), (1, 16)],
  .pool [(19, 1), (13, 7), (7, 13), (1, 19)],
  .prefix [(7, 1), (1, 7)],
  .prefix [(7, 1), (1, 7)],
  .pool [(16, 1), (13, 8), (8, 13), (1, 16)],
  .pool [(16, 1), (23, 8), (1, 16), (8, 23)],
  .prefix [(8, 1), (1, 8)],
  .prefix [(1, 1), (13, 13)],
  .prefix [(13, 1), (1, 13)],
  .prefix [(13, 1), (1, 13)],
  .prefix [(7, 2), (2, 7)],
  .pool [(19, 2), (14, 7), (7, 14), (2, 19)],
  .prefix [(7, 2), (2, 7)],
  .pool [(16, 5), (5, 8), (8, 11), (11, 16)],
  .grow (.matching [(8, 5), (5, 8)]),
  .prefix [(8, 5), (5, 8)],
  .prefix [(8, 5), (5, 8)],
  .pool [(10, 5), (5, 10), (19, 14), (14, 19)],
  .pool [(22, 5), (17, 10), (10, 17), (5, 22)],
  .prefix [(10, 5), (5, 10)],
  .prefix [(10, 5), (5, 10)],
  .prefix [(10, 5), (5, 10)],
  .prefix [(5, 5), (11, 11)],
  .pool [(23, 5), (17, 11), (11, 17), (5, 23)],
  .prefix [(11, 5), (5, 11)],
  .grow (.matching [(8, 7), (7, 8)]),
  .prefix [(8, 7), (7, 8)],
  .prefix [(8, 7), (7, 8)],
  .pool [(11, 8), (16, 11), (8, 13), (13, 16)],
  .pool [(23, 8), (16, 11), (11, 16), (8, 23)],
  .prefix [(11, 8), (8, 11)],
  .pool [(23, 8), (17, 16), (16, 17), (8, 23)],
  .prefix [(19, 8), (8, 19)],
  .prefix [(23, 8), (8, 23)],
  .prefix [(11, 10), (10, 11)],
  .pool [(23, 10), (22, 11), (11, 22), (10, 23)],
  .prefix [(11, 10), (10, 11)] ]

/-- Level 4 of the census at order 24 and target 12. -/
def census24_12_4 : List Action := [
  .prefix [(16, 5), (17, 8), (5, 16), (8, 17)],
  .prefix [(16, 5), (19, 8), (5, 16), (8, 19)],
  .prefix [(16, 7), (17, 8), (7, 16), (8, 17)],
  .prefix [(16, 7), (19, 8), (7, 16), (8, 19)] ]

/-- The levels of the census at order 24 and target 12. -/
def census24_12 : List (List Action) := [census24_12_0, census24_12_1, census24_12_2, census24_12_3, census24_12_4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 24 and target 12. -/
theorem census24_12_ok : CensusKernel.check 24 12 [] census24_12 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
