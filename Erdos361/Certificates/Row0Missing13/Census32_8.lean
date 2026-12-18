module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 32 and target 8

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 32 and target 8. -/
def census32_8_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 32 and target 8. -/
def census32_8_1 : List Action := [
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
  .pool [(31, 17), (30, 22), (28, 25), (17, 27), (22, 28), (25, 30), (27, 31)],
  .cosets,
  .pool [(29, 21), (28, 22), (27, 23), (25, 25), (23, 27), (22, 28), (21, 29)],
  .pool [(27, 22), (23, 23), (22, 27)],
  .pool [(28, 23), (25, 25), (23, 28)],
  .prefix [(25, 25)],
  .pool [(29, 27), (28, 28), (27, 29)],
  .prefix [(28, 28)] ]

/-- Level 2 of the census at order 32 and target 8. -/
def census32_8_2 : List Action := [
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(25, 1), (30, 17), (28, 25), (1, 28), (17, 30)],
  .pool [(1, 1), (27, 21), (22, 22), (21, 23), (23, 27)],
  .pool [(23, 1), (22, 22), (1, 23)],
  .pool [(28, 1), (23, 23), (1, 28)],
  .pool [(28, 1), (25, 25), (1, 28)],
  .pool [(1, 1), (30, 27), (29, 28), (28, 29), (27, 30)],
  .pool [(1, 1), (29, 28), (28, 29)],
  .prefix [(1, 1)],
  .grow .site,
  .cosets,
  .pool [(16, 3), (15, 9), (12, 12), (9, 15), (3, 16)],
  .cosets,
  .pool [(21, 3), (29, 12), (27, 15), (19, 19), (3, 21), (15, 27), (12, 29)],
  .cosets,
  .cosets,
  .pool [(16, 3), (29, 15), (28, 16), (3, 28), (15, 29)],
  .cosets,
  .pool [(30, 3), (19, 19), (3, 22), (29, 27), (28, 28), (27, 29), (22, 30)],
  .pool [(28, 3), (21, 21), (25, 22), (22, 25), (3, 28)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .pool [(28, 3), (27, 27), (3, 28)],
  .prefix [(3, 3)],
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(29, 5), (28, 13), (19, 16), (21, 19), (5, 21), (16, 28), (13, 29)],
  .pool [(28, 5), (19, 14), (27, 17), (5, 19), (17, 23), (23, 27), (14, 28)],
  .cosets,
  .pool [(5, 5), (22, 17), (17, 22)],
  .pool [(19, 5), (27, 19), (23, 22), (22, 23), (5, 28)],
  .pool [(28, 5), (21, 21), (27, 22), (22, 27), (5, 28)],
  .prefix [(5, 5)],
  .site,
  .prefix [(5, 5)],
  .cosets,
  .pool [(12, 6), (9, 9), (23, 12), (15, 15), (6, 29)],
  .cosets,
  .cosets,
  .pool [(31, 6), (29, 13), (6, 16), (25, 19), (16, 25), (13, 29), (19, 31)],
  .pool [(29, 6), (6, 15), (23, 16), (16, 23), (15, 29)],
  .cosets,
  .pool [(31, 6), (29, 19), (27, 23), (25, 25), (23, 27), (19, 29), (6, 31)],
  .pool [(27, 6), (25, 21), (23, 23), (21, 25), (6, 27)],
  .prefix [(6, 6)],
  .site,
  .prefix [(6, 6)],
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(30, 7), (28, 17), (25, 22), (27, 25), (17, 27), (22, 28), (7, 30)],
  .pool [(7, 7), (25, 21), (21, 25)],
  .pool [(23, 7), (22, 22), (7, 23)],
  .pool [(30, 7), (28, 23), (25, 25), (23, 28), (7, 30)],
  .pool [(28, 7), (25, 25), (7, 28)],
  .prefix [(7, 7)],
  .site ]

/-- Level 3 of the census at order 32 and target 8. -/
def census32_8_3 : List Action := [
  .pool [(12, 3), (7, 6), (6, 7), (9, 9), (3, 12)],
  .pool [(15, 3), (12, 6), (9, 9), (6, 12), (3, 15)],
  .pool [(27, 3), (19, 6), (6, 11), (21, 16), (11, 19), (16, 21), (3, 27)],
  .pool [(21, 3), (12, 6), (15, 12), (3, 15), (6, 21)],
  .pool [(19, 3), (16, 6), (13, 13), (6, 16), (3, 19)],
  .prefix [(3, 6)],
  .pool [(27, 3), (19, 6), (6, 16), (3, 19), (16, 27)],
  .prefix [(19, 3), (6, 6), (3, 19)],
  .prefix [(3, 6)],
  .prefix [(3, 6)] ]

/-- The levels of the census at order 32 and target 8. -/
def census32_8 : List (List Action) := [census32_8_0, census32_8_1, census32_8_2, census32_8_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 8. -/
theorem census32_8_ok : CensusKernel.check 32 8 [] census32_8 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
