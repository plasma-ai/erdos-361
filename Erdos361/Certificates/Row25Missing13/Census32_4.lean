module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 32 and target 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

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
  .pool [(27, 22), (22, 27)],
  .pool [(28, 23), (26, 24), (24, 26), (23, 28)],
  .pool [(27, 24), (24, 27)],
  .pool [(29, 26), (28, 27), (27, 28), (26, 29)],
  .pool [(28, 27), (27, 28)] ]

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
  .site,
  .site,
  .pool [(3, 3), (26, 23), (23, 24), (24, 26)],
  .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(30, 5), (28, 15), (20, 20), (22, 22), (15, 27), (27, 28), (5, 30)],
  .cosets,
  .pool [(5, 5), (23, 19), (19, 20), (20, 23)],
  .site,
  .site,
  .prefix [(5, 5), (23, 23)],
  .site,
  .pool [(19, 7), (7, 8), (16, 19), (8, 23)],
  .pool [(28, 7), (23, 10), (20, 14), (21, 20), (10, 21), (14, 23), (7, 28)],
  .cosets,
  .cosets,
  .pool [(30, 7), (24, 16), (19, 19), (7, 21), (23, 23), (21, 24), (16, 30)],
  .pool [(24, 7), (19, 19), (20, 20), (7, 24)],
  .site,
  .pool [(24, 7), (23, 21), (21, 23), (7, 24)],
  .pool [(26, 7), (24, 23), (23, 24), (7, 26)],
  .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(23, 8), (19, 19), (21, 21), (8, 23)],
  .pool [(23, 8), (22, 21), (21, 22), (8, 23)],
  .prefix [(22, 8), (8, 22)],
  .site,
  .prefix [(8, 8), (24, 24)] ]

/-- The levels of the census at order 32 and target 4. -/
def census32_4 : List (List Action) := [census32_4_0, census32_4_1, census32_4_2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 32 and target 4. -/
theorem census32_4_ok : CensusKernel.check 32 4 [] census32_4 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
