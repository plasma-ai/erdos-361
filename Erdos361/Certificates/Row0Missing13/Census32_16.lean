module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 32 and target 16

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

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
  .pool [(27, 19), (26, 22), (25, 25), (22, 26), (19, 27)],
  .cosets,
  .pool [(25, 22), (23, 23), (22, 25)],
  .pool [(30, 23), (26, 26), (29, 27), (27, 29), (23, 30)],
  .site,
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
  .pool [(25, 1), (21, 18), (19, 19), (18, 21), (1, 25)],
  .pool [(22, 1), (19, 19), (1, 22)],
  .pool [(22, 1), (21, 21), (1, 22)],
  .prefix [(1, 1)],
  .site,
  .prefix [(1, 1)],
  .site,
  .prefix [(1, 1)],
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(21, 2), (30, 15), (27, 17), (19, 19), (17, 21), (2, 27), (15, 30)],
  .pool [(25, 2), (19, 17), (18, 18), (2, 19), (17, 25)],
  .pool [(29, 2), (21, 18), (27, 19), (25, 21), (19, 25), (18, 27), (2, 29)],
  .site,
  .pool [(2, 2), (29, 21), (21, 29)],
  .site,
  .site,
  .prefix [(2, 2)],
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .pool [(27, 3), (26, 17), (22, 18), (18, 19), (17, 22), (19, 26), (3, 27)],
  .pool [(25, 3), (23, 18), (19, 19), (18, 23), (3, 25)],
  .pool [(3, 3), (27, 19), (22, 22), (19, 25), (25, 27)],
  .pool [(25, 3), (22, 22), (3, 25)],
  .pool [(3, 3), (26, 23), (23, 26)],
  .site,
  .prefix [(3, 3)],
  .site,
  .prefix [(3, 3)],
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .pool [(18, 5), (27, 17), (22, 18), (17, 22), (5, 30)],
  .pool [(21, 5), (27, 18), (23, 21), (18, 23), (5, 29)],
  .pool [(31, 5), (30, 21), (29, 23), (21, 26), (23, 29), (5, 30), (26, 31)],
  .prefix [(5, 5)],
  .pool [(5, 5), (27, 23), (23, 27)],
  .prefix [(5, 5)],
  .site,
  .prefix [(5, 5)],
  .cosets,
  .cosets,
  .pool [(22, 6), (19, 11), (17, 17), (6, 19), (11, 22)],
  .cosets,
  .cosets,
  .pool [(22, 6), (17, 17), (6, 22)],
  .pool [(22, 6), (26, 19), (25, 22), (6, 25), (19, 26)],
  .pool [(27, 6), (22, 22), (25, 23), (23, 25), (6, 27)],
  .pool [(29, 6), (27, 23), (26, 26), (23, 27), (6, 29)],
  .prefix [(6, 6)],
  .prefix [(6, 6)],
  .site,
  .cosets,
  .pool [(21, 7), (25, 11), (14, 14), (18, 18), (7, 21), (11, 22), (22, 25)],
  .cosets,
  .cosets,
  .pool [(31, 7), (30, 15), (21, 21), (23, 22), (22, 23), (15, 30), (7, 31)],
  .pool [(19, 7), (25, 18), (21, 19), (7, 21), (18, 25)],
  .pool [(7, 7), (25, 19), (19, 25)],
  .pool [(30, 7), (29, 21), (21, 22), (25, 23), (23, 25), (22, 29), (7, 30)],
  .pool [(23, 7), (22, 22), (7, 23)],
  .pool [(30, 7), (29, 23), (26, 26), (23, 29), (7, 30)],
  .site,
  .prefix [(7, 7)],
  .prefix [(7, 7)] ]

/-- Level 3 of the census at order 32 and target 16. -/
def census32_16_3 : List Action := [
  .cosets,
  .pool [(27, 1), (9, 2), (17, 9), (25, 17), (18, 18), (1, 25), (2, 27)],
  .pool [(19, 1), (2, 2), (18, 17), (17, 18), (1, 19)],
  .pool [(21, 1), (18, 2), (19, 18), (1, 19), (2, 21)],
  .site,
  .prefix [(21, 1), (2, 2), (1, 21)],
  .site,
  .prefix [(1, 2)],
  .prefix [(2, 1), (1, 2), (29, 29)],
  .prefix [(1, 2)],
  .cosets,
  .pool [(22, 3), (6, 6), (19, 11), (11, 19), (3, 22)],
  .prefix [(17, 3), (6, 6), (3, 17)],
  .pool [(25, 3), (6, 6), (22, 19), (19, 22), (3, 25)],
  .pool [(27, 3), (22, 6), (25, 22), (3, 25), (6, 27)],
  .prefix [(6, 3), (3, 6), (23, 23)],
  .site,
  .prefix [(6, 3), (3, 6), (26, 26)],
  .site,
  .prefix [(3, 6)],
  .pool [(26, 5), (10, 10), (21, 13), (13, 21), (5, 26)],
  .cosets,
  .prefix [(10, 5), (5, 10), (17, 17)],
  .pool [(29, 5), (10, 10), (26, 21), (21, 26), (5, 29)],
  .prefix [(5, 10)],
  .prefix [(10, 5), (5, 10), (26, 26)],
  .site,
  .site ]

/-- The levels of the census at order 32 and target 16. -/
def census32_16 : List (List Action) := [census32_16_0, census32_16_1, census32_16_2, census32_16_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 16. -/
theorem census32_16_ok : CensusKernel.check 32 16 [] census32_16 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
