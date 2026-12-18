module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 32 and target 16

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 32 and target 16. -/
def census32_16_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 32 and target 16. -/
def census32_16_1 : List Action := [
  .grow .site,
  .grow .site,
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
  .pool [(29, 18), (27, 19), (25, 21), (23, 23), (21, 25), (19, 27), (18, 29)],
  .pool [(26, 19), (25, 22), (22, 25), (19, 26)],
  .cosets,
  .pool [(23, 22), (22, 23)],
  .pool [(29, 23), (27, 26), (26, 27), (23, 29)],
  .site,
  .site ]

/-- Level 2 of the census at order 32 and target 16. -/
def census32_16_2 : List Action := [
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(21, 1), (19, 18), (18, 19), (1, 21)],
  .prefix [(19, 1), (1, 19)],
  .prefix [(1, 1), (21, 21)],
  .site,
  .site,
  .site,
  .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(21, 2), (30, 15), (27, 17), (19, 19), (17, 21), (2, 27), (15, 30)],
  .pool [(19, 2), (18, 17), (2, 18), (17, 19)],
  .pool [(29, 2), (21, 18), (27, 19), (25, 21), (19, 25), (18, 27), (2, 29)],
  .site,
  .prefix [(21, 2), (2, 21)],
  .site,
  .site,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .pool [(27, 3), (26, 17), (22, 18), (18, 19), (17, 22), (19, 26), (3, 27)],
  .pool [(23, 3), (19, 18), (18, 19), (3, 23)],
  .pool [(25, 3), (22, 19), (19, 22), (3, 25)],
  .prefix [(3, 3), (22, 22)],
  .prefix [(3, 3), (23, 23)],
  .site,
  .site,
  .site,
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .pool [(5, 5), (22, 17), (17, 18), (18, 22)],
  .pool [(23, 5), (21, 18), (18, 21), (5, 23)],
  .pool [(31, 5), (30, 21), (29, 23), (21, 26), (23, 29), (5, 30), (26, 31)],
  .site,
  .prefix [(23, 5), (5, 23)],
  .site,
  .site,
  .cosets,
  .cosets,
  .pool [(19, 6), (17, 11), (6, 17), (11, 19)],
  .cosets,
  .cosets,
  .prefix [(17, 6), (6, 17)],
  .pool [(25, 6), (22, 19), (6, 22), (19, 25)],
  .pool [(22, 6), (25, 22), (23, 23), (6, 27)],
  .pool [(27, 6), (26, 23), (23, 26), (6, 27)],
  .site,
  .site,
  .cosets,
  .pool [(21, 7), (25, 11), (14, 14), (18, 18), (7, 21), (11, 22), (22, 25)],
  .cosets,
  .cosets,
  .pool [(31, 7), (30, 15), (21, 21), (23, 22), (22, 23), (15, 30), (7, 31)],
  .pool [(21, 7), (19, 18), (18, 19), (7, 21)],
  .prefix [(7, 7), (19, 19)],
  .pool [(30, 7), (29, 21), (21, 22), (25, 23), (23, 25), (22, 29), (7, 30)],
  .prefix [(22, 7), (7, 22)],
  .pool [(29, 7), (26, 23), (23, 26), (7, 29)],
  .site,
  .site ]

/-- Level 3 of the census at order 32 and target 16. -/
def census32_16_3 : List Action := [
  .cosets,
  .pool [(27, 1), (9, 2), (17, 9), (25, 17), (18, 18), (1, 25), (2, 27)],
  .pool [(2, 1), (18, 2), (17, 18), (1, 19)],
  .pool [(19, 1), (2, 2), (18, 18), (1, 19)],
  .site,
  .prefix [(2, 1), (1, 2)],
  .site,
  .site,
  .prefix [(2, 1), (1, 2)],
  .cosets,
  .pool [(6, 3), (19, 6), (3, 11), (11, 19)],
  .prefix [(6, 3), (3, 6)],
  .pool [(6, 3), (22, 6), (19, 22), (3, 25)],
  .pool [(25, 3), (6, 6), (22, 22), (3, 25)],
  .prefix [(6, 3), (3, 6)],
  .site,
  .prefix [(6, 3), (3, 6)],
  .site,
  .pool [(10, 5), (21, 10), (5, 13), (13, 21)],
  .cosets,
  .prefix [(10, 5), (5, 10)],
  .pool [(10, 5), (26, 10), (21, 26), (5, 29)],
  .site,
  .prefix [(10, 5), (5, 10)],
  .site ]

/-- The levels of the census at order 32 and target 16. -/
def census32_16 : List (List Action) := [census32_16_0, census32_16_1, census32_16_2, census32_16_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 16. -/
theorem census32_16_ok : CensusKernel.check 32 16 [] census32_16 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
