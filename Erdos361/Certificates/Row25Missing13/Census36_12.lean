module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 36 and target 12

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 36 and target 12. -/
def census36_12_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 36 and target 12. -/
def census36_12_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .cosets,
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
  .cosets,
  .cosets,
  .cosets,
  .pool [(31, 25), (29, 26), (27, 27), (26, 29), (25, 31)],
  .prefix [(26, 26)],
  .prefix [(27, 27)],
  .site,
  .prefix [(31, 31)] ]

/-- Level 2 of the census at order 36 and target 12. -/
def census36_12_2 : List Action := [
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .pool [(29, 1), (26, 15), (20, 19), (25, 20), (22, 22), (19, 25), (15, 26), (1, 29)],
  .cosets,
  .cosets,
  .cosets,
  .pool [(29, 1), (35, 20), (34, 25), (33, 29), (1, 31), (20, 33), (25, 34), (31, 35)],
  .pool [(1, 1), (35, 22), (34, 27), (33, 29), (32, 32), (29, 33), (27, 34), (22, 35)],
  .pool [(1, 1), (26, 25), (25, 26)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .pool [(1, 1), (32, 31), (31, 32)],
  .prefix [(1, 1)],
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(35, 2), (29, 20), (34, 25), (33, 27), (20, 29), (27, 33), (25, 34), (2, 35)],
  .pool [(26, 2), (29, 25), (27, 26), (25, 27), (2, 33)],
  .pool [(27, 2), (26, 26), (2, 27)],
  .pool [(29, 2), (27, 27), (2, 29)],
  .prefix [(2, 2)],
  .pool [(2, 2), (32, 31), (31, 32)],
  .prefix [(2, 2)],
  .cosets,
  .grow .site,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(34, 5), (32, 22), (25, 23), (29, 25), (27, 27), (23, 29), (22, 32), (5, 34)],
  .cosets,
  .prefix [(5, 5)],
  .site,
  .pool [(5, 5), (29, 27), (27, 29)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(26, 8), (22, 15), (19, 19), (15, 22), (8, 26)],
  .cosets,
  .cosets,
  .pool [(35, 8), (33, 19), (31, 22), (26, 25), (22, 26), (8, 31), (19, 33), (25, 35)],
  .pool [(29, 8), (8, 22), (25, 23), (23, 25), (22, 29)],
  .pool [(35, 8), (33, 23), (31, 26), (29, 27), (23, 29), (26, 31), (27, 33), (8, 35)],
  .pool [(27, 8), (25, 25), (8, 27)],
  .pool [(8, 8), (27, 26), (26, 27)],
  .site,
  .site ]

/-- Level 3 of the census at order 36 and target 12. -/
def census36_12_3 : List Action := [
  .cosets,
  .pool [(31, 1), (13, 7), (25, 13), (26, 18), (19, 19), (7, 25), (18, 26), (1, 31)],
  .cosets,
  .prefix [(1, 1)],
  .pool [(32, 1), (1, 7), (31, 18), (26, 19), (25, 25), (19, 26), (7, 31), (18, 32)],
  .prefix [(19, 1), (7, 7), (1, 19)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .site,
  .site,
  .grow .site,
  .pool [(31, 2), (9, 9), (14, 14), (29, 19), (27, 26), (26, 27), (19, 29), (2, 31)],
  .pool [(26, 2), (34, 9), (32, 17), (19, 18), (9, 19), (2, 26), (18, 32), (17, 34)],
  .pool [(20, 2), (2, 9), (27, 20), (18, 29), (9, 31)],
  .pool [(31, 2), (26, 9), (9, 19), (2, 26), (19, 31)],
  .prefix [(20, 2), (9, 9), (2, 20)],
  .prefix [(2, 2)],
  .prefix [(9, 2), (2, 9), (27, 27)],
  .prefix [(2, 2)],
  .prefix [(2, 2)],
  .pool [(11, 5), (31, 9), (27, 10), (22, 11), (10, 22), (26, 26), (5, 27), (9, 31)],
  .pool [(11, 5), (5, 9), (9, 18)],
  .grow .site,
  .pool [(32, 5), (5, 9), (31, 18), (26, 23), (27, 26), (23, 27), (9, 31), (18, 32)],
  .prefix [(20, 5), (9, 9), (5, 20)],
  .prefix [(5, 5), (22, 9), (9, 22)],
  .prefix [(23, 5), (9, 9), (5, 23)],
  .site,
  .site,
  .prefix [(5, 5)],
  .pool [(35, 5), (29, 11), (23, 17), (22, 18), (18, 22), (11, 23), (5, 29), (17, 35)],
  .pool [(11, 5), (5, 11), (18, 35)],
  .prefix [(5, 5), (20, 11), (11, 20)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .site,
  .pool [(35, 8), (11, 9), (9, 10), (27, 11), (26, 17), (17, 26), (10, 27), (8, 35)],
  .prefix [(8, 8)],
  .prefix [(14, 8), (9, 9), (8, 14)],
  .grow .site,
  .pool [(26, 8), (8, 9), (19, 18), (9, 19), (18, 35)],
  .prefix [(8, 8)],
  .prefix [(8, 8)],
  .prefix [(8, 8)] ]

/-- Level 4 of the census at order 36 and target 12. -/
def census36_12_4 : List Action := [
  .grow .site,
  .pool [(20, 2), (9, 9), (11, 11), (2, 20), (27, 27)],
  .prefix [(11, 2), (9, 9), (2, 11)],
  .prefix [(2, 2)],
  .grow .site,
  .pool [(23, 5), (22, 9), (14, 14), (9, 22), (5, 23)],
  .pool [(23, 5), (9, 9), (14, 14), (5, 23), (27, 27)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .prefix [(5, 5)],
  .grow .site,
  .prefix [(17, 8), (9, 9), (8, 17)],
  .prefix [(17, 8), (9, 9), (8, 17)],
  .prefix [(8, 8)] ]

/-- Level 5 of the census at order 36 and target 12. -/
def census36_12_5 : List Action := [
  .grow (.period 9),
  .prefix [(11, 2), (9, 11), (2, 18)],
  .prefix [(2, 2)],
  .grow (.period 9),
  .prefix [(14, 5), (9, 14), (5, 18)],
  .prefix [(14, 5), (5, 14), (9, 18)],
  .prefix [(5, 5)],
  .prefix [(19, 8), (18, 9), (17, 17), (9, 18), (8, 19)],
  .grow (.period 9),
  .prefix [(17, 8), (9, 17), (8, 18)],
  .prefix [(8, 8)] ]

/-- Level 6 of the census at order 36 and target 12. -/
def census36_12_6 : List Action := [
  .grow (.period 9),
  .prefix [(11, 2), (2, 11), (9, 18)],
  .grow (.period 9),
  .prefix [(23, 5), (18, 9), (14, 14), (9, 18), (5, 23)],
  .prefix [(14, 5), (5, 14), (9, 18)],
  .grow (.period 9),
  .prefix [(17, 8), (8, 17), (9, 18)] ]

/-- Level 7 of the census at order 36 and target 12. -/
def census36_12_7 : List Action := [
  .grow (.period 9),
  .grow (.period 9),
  .grow (.period 9) ]

/-- The levels of the census at order 36 and target 12. -/
def census36_12 : List (List Action) := [census36_12_0, census36_12_1, census36_12_2, census36_12_3, census36_12_4, census36_12_5, census36_12_6, census36_12_7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 36 and target 12. -/
theorem census36_12_ok : CensusKernel.check 36 12 [] census36_12 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
