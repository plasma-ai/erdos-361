module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 32 and target 8

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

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
  .pool [(23, 22), (22, 23)],
  .pool [(25, 23), (23, 25)],
  .site,
  .pool [(28, 27), (27, 28)] ]

/-- Level 2 of the census at order 32 and target 8. -/
def census32_8_2 : List Action := [
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(28, 1), (25, 17), (17, 25), (1, 28)],
  .pool [(23, 1), (22, 21), (21, 22), (1, 23)],
  .prefix [(1, 1), (22, 22)],
  .prefix [(23, 1), (1, 23)],
  .prefix [(25, 1), (1, 25)],
  .pool [(1, 1), (29, 27), (28, 28), (27, 29)],
  .prefix [(1, 1), (28, 28)],
  .grow .site,
  .cosets,
  .pool [(15, 3), (12, 9), (9, 12), (3, 15)],
  .cosets,
  .pool [(21, 3), (29, 12), (27, 15), (19, 19), (3, 21), (15, 27), (12, 29)],
  .cosets,
  .cosets,
  .pool [(28, 3), (16, 15), (3, 16), (15, 28)],
  .cosets,
  .pool [(30, 3), (19, 19), (3, 22), (29, 27), (28, 28), (27, 29), (22, 30)],
  .pool [(21, 3), (25, 21), (22, 22), (3, 28)],
  .site,
  .site,
  .prefix [(3, 3), (27, 27)],
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(29, 5), (28, 13), (19, 16), (21, 19), (5, 21), (16, 28), (13, 29)],
  .pool [(28, 5), (19, 14), (27, 17), (5, 19), (17, 23), (23, 27), (14, 28)],
  .cosets,
  .prefix [(5, 5), (17, 17)],
  .pool [(19, 5), (23, 19), (22, 22), (5, 28)],
  .pool [(21, 5), (27, 21), (22, 22), (5, 28)],
  .site,
  .site,
  .cosets,
  .pool [(15, 6), (12, 9), (9, 12), (6, 15)],
  .cosets,
  .cosets,
  .pool [(31, 6), (29, 13), (6, 16), (25, 19), (16, 25), (13, 29), (19, 31)],
  .pool [(6, 6), (15, 15), (23, 16), (16, 23)],
  .cosets,
  .pool [(31, 6), (29, 19), (27, 23), (25, 25), (23, 27), (19, 29), (6, 31)],
  .pool [(25, 6), (23, 21), (21, 23), (6, 25)],
  .site,
  .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(30, 7), (28, 17), (25, 22), (27, 25), (17, 27), (22, 28), (7, 30)],
  .prefix [(7, 7), (21, 21)],
  .prefix [(22, 7), (7, 22)],
  .pool [(28, 7), (25, 23), (23, 25), (7, 28)],
  .prefix [(7, 7), (25, 25)],
  .site ]

/-- Level 3 of the census at order 32 and target 8. -/
def census32_8_3 : List Action := [
  .pool [(7, 3), (9, 6), (6, 7), (3, 12)],
  .pool [(12, 6), (9, 9), (6, 12), (3, 15)],
  .pool [(27, 3), (19, 6), (6, 11), (21, 16), (11, 19), (16, 21), (3, 27)],
  .pool [(15, 3), (12, 6), (6, 12), (3, 15)],
  .pool [(6, 3), (16, 6), (13, 13), (3, 19)],
  .site,
  .pool [(19, 3), (6, 6), (3, 19), (16, 27)],
  .prefix [(6, 3), (3, 6)],
  .site ]

/-- The levels of the census at order 32 and target 8. -/
def census32_8 : List (List Action) := [census32_8_0, census32_8_1, census32_8_2, census32_8_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 8. -/
theorem census32_8_ok : CensusKernel.check 32 8 [] census32_8 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
