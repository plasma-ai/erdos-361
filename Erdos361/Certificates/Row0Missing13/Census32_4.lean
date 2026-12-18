module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 32 and target 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 32 and target 4. -/
def census32_4_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 32 and target 4. -/
def census32_4_1 : List Action := [
  .grow .site,
  .grow .site,
  .cosets,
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
  .pool [(29, 22), (22, 27), (27, 29)],
  .pool [(29, 23), (28, 24), (26, 26), (24, 28), (23, 29)],
  .pool [(29, 24), (27, 27), (24, 29)],
  .pool [(30, 26), (29, 27), (28, 28), (27, 29), (26, 30)],
  .pool [(29, 27), (28, 28), (27, 29)],
  .prefix [(28, 28)] ]

/-- Level 2 of the census at order 32 and target 4. -/
def census32_4_2 : List Action := [
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(28, 3), (10, 10), (22, 14), (21, 19), (19, 21), (14, 22), (3, 28)],
  .cosets,
  .pool [(24, 3), (29, 14), (28, 21), (3, 23), (23, 24), (21, 28), (14, 29)],
  .cosets,
  .cosets,
  .pool [(3, 3), (29, 20), (26, 21), (23, 22), (22, 23), (21, 26), (20, 29)],
  .prefix [(3, 3)],
  .site,
  .pool [(28, 3), (23, 23), (3, 24), (26, 26), (24, 28)],
  .site,
  .prefix [(3, 3)],
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(30, 5), (28, 15), (20, 20), (22, 22), (15, 27), (27, 28), (5, 30)],
  .cosets,
  .pool [(24, 5), (19, 19), (5, 20), (23, 23), (20, 24)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .pool [(24, 5), (23, 23), (5, 24)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .pool [(23, 7), (19, 8), (16, 19), (8, 23), (7, 24)],
  .pool [(28, 7), (23, 10), (20, 14), (21, 20), (10, 21), (14, 23), (7, 28)],
  .cosets,
  .cosets,
  .pool [(30, 7), (24, 16), (19, 19), (7, 21), (23, 23), (21, 24), (16, 30)],
  .pool [(26, 7), (24, 19), (7, 20), (19, 24), (20, 26)],
  .prefix [(7, 7)],
  .pool [(28, 7), (24, 21), (23, 23), (21, 24), (7, 28)],
  .pool [(28, 7), (26, 23), (24, 24), (23, 26), (7, 28)],
  .site,
  .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(19, 8), (24, 19), (23, 21), (21, 23), (8, 29)],
  .pool [(22, 8), (24, 21), (23, 22), (21, 23), (8, 27)],
  .pool [(27, 8), (22, 22), (8, 27)],
  .site,
  .pool [(27, 8), (24, 24), (8, 27)],
  .prefix [(8, 8)] ]

/-- The levels of the census at order 32 and target 4. -/
def census32_4 : List (List Action) := [census32_4_0, census32_4_1, census32_4_2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 4. -/
theorem census32_4_ok : CensusKernel.check 32 4 [] census32_4 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
