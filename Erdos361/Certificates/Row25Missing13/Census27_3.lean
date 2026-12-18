module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 27 and target 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 27 and target 3. -/
def census27_3_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 27 and target 3. -/
def census27_3_1 : List Action := [
  .grow .site,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(24, 17), (22, 18), (18, 22), (17, 24)],
  .pool [(25, 18), (23, 20), (20, 23), (18, 25)],
  .pool [(23, 20), (20, 23)],
  .pool [(25, 22), (24, 23), (23, 24), (22, 25)],
  .pool [(24, 23), (23, 24)] ]

/-- Level 2 of the census at order 27 and target 3. -/
def census27_3_2 : List Action := [
  .cosets,
  .cosets,
  .pool [(2, 2), (7, 6), (23, 7), (6, 25)],
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .pool [(22, 2), (17, 16), (20, 17), (18, 18), (16, 20), (2, 22)],
  .prefix [(17, 2), (2, 17)],
  .pool [(2, 2), (23, 18), (18, 20), (20, 23)],
  .prefix [(20, 2), (2, 20)],
  .prefix [(22, 2), (2, 22)],
  .pool [(16, 5), (22, 6), (11, 7), (7, 11), (5, 16), (6, 22)],
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .pool [(24, 5), (23, 13), (16, 14), (5, 16), (14, 23), (13, 24)],
  .pool [(23, 5), (5, 14), (22, 17), (18, 18), (14, 22), (17, 23)],
  .pool [(24, 5), (23, 16), (17, 17), (16, 22), (22, 23), (5, 24)],
  .prefix [(5, 5), (17, 17)],
  .site,
  .prefix [(5, 5), (22, 22)],
  .grow .site,
  .cosets,
  .cosets,
  .pool [(24, 8), (23, 16), (20, 18), (18, 20), (16, 23), (8, 24)],
  .prefix [(17, 8), (8, 17)],
  .pool [(25, 8), (20, 18), (18, 20), (8, 25)],
  .pool [(25, 8), (23, 20), (20, 23), (8, 25)],
  .prefix [(23, 8), (8, 23)],
  .site ]

/-- Level 3 of the census at order 27 and target 3. -/
def census27_3_3 : List Action := [
  .grow .site,
  .prefix [(9, 2), (2, 9)],
  .site,
  .pool [(14, 5), (13, 9), (9, 13), (5, 14)],
  .grow .site,
  .site,
  .prefix [(9, 5), (5, 9)],
  .prefix [(9, 5), (5, 9)],
  .grow .site,
  .prefix [(9, 8), (8, 9)],
  .site ]

/-- Level 4 of the census at order 27 and target 3. -/
def census27_3_4 : List Action := [
  .grow (.period 9),
  .prefix [(2, 2), (9, 9)],
  .grow (.period 9),
  .prefix [(14, 5), (22, 9), (5, 14), (9, 22)],
  .prefix [(5, 5), (9, 9)],
  .grow (.period 9),
  .prefix [(8, 8), (9, 9)] ]

/-- Level 5 of the census at order 27 and target 3. -/
def census27_3_5 : List Action := [
  .grow (.period 9),
  .grow (.period 9),
  .grow (.period 9) ]

/-- The levels of the census at order 27 and target 3. -/
def census27_3 : List (List Action) := [census27_3_0, census27_3_1, census27_3_2, census27_3_3, census27_3_4, census27_3_5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 27 and target 3. -/
theorem census27_3_ok : CensusKernel.check 27 3 [] census27_3 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
