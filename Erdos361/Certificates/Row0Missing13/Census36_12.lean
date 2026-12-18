module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 36 and target 12

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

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
  .pool [(32, 25), (31, 26), (29, 27), (27, 29), (26, 31), (25, 32)],
  .pool [(27, 26), (26, 27)],
  .pool [(29, 27), (27, 29)],
  .site,
  .pool [(32, 31), (31, 32)] ]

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
  .pool [(27, 1), (26, 25), (25, 26), (1, 27)],
  .prefix [(1, 1), (26, 26)],
  .prefix [(27, 1), (1, 27)],
  .prefix [(29, 1), (1, 29)],
  .pool [(1, 1), (33, 31), (32, 32), (31, 33)],
  .prefix [(1, 1), (32, 32)],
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
  .pool [(26, 2), (31, 25), (29, 26), (27, 27), (25, 29), (2, 33)],
  .pool [(26, 2), (31, 26), (27, 27), (2, 35)],
  .pool [(2, 2), (32, 27), (27, 29), (29, 32)],
  .prefix [(29, 2), (2, 29)],
  .pool [(2, 2), (33, 31), (32, 32), (31, 33)],
  .prefix [(2, 2), (32, 32)],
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
  .prefix [(25, 5), (5, 25)],
  .site,
  .pool [(32, 5), (29, 27), (27, 29), (5, 32)],
  .prefix [(5, 5), (29, 29)],
  .prefix [(5, 5), (31, 31)],
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(29, 8), (26, 15), (22, 19), (19, 22), (15, 26), (8, 29)],
  .cosets,
  .cosets,
  .pool [(35, 8), (33, 19), (31, 22), (26, 25), (22, 26), (8, 31), (19, 33), (25, 35)],
  .pool [(33, 8), (29, 22), (8, 23), (25, 25), (23, 29), (22, 33)],
  .pool [(35, 8), (33, 23), (31, 26), (29, 27), (23, 29), (26, 31), (27, 33), (8, 35)],
  .pool [(29, 8), (27, 25), (25, 27), (8, 29)],
  .pool [(31, 8), (8, 26), (27, 27), (26, 31)],
  .site,
  .site ]

/-- Level 3 of the census at order 36 and target 12. -/
def census36_12_3 : List Action := [
  .cosets,
  .pool [(31, 1), (13, 7), (25, 13), (26, 18), (19, 19), (7, 25), (18, 26), (1, 31)],
  .cosets,
  .prefix [(7, 1), (1, 7)],
  .pool [(32, 1), (1, 7), (31, 18), (26, 19), (25, 25), (19, 26), (7, 31), (18, 32)],
  .pool [(7, 1), (25, 7), (19, 19), (1, 26)],
  .prefix [(7, 1), (1, 7)],
  .prefix [(7, 1), (1, 7)],
  .site,
  .site,
  .grow .site,
  .pool [(31, 2), (9, 9), (14, 14), (29, 19), (27, 26), (26, 27), (19, 29), (2, 31)],
  .pool [(26, 2), (34, 9), (32, 17), (19, 18), (9, 19), (2, 26), (18, 32), (17, 34)],
  .pool [(20, 2), (2, 9), (29, 18), (27, 20), (18, 29), (9, 31)],
  .pool [(26, 2), (32, 9), (31, 19), (9, 26), (2, 31), (19, 32)],
  .pool [(2, 2), (9, 9), (27, 20), (20, 27)],
  .prefix [(9, 2), (2, 9)],
  .pool [(29, 2), (9, 9), (27, 27), (2, 29)],
  .prefix [(9, 2), (2, 9)],
  .prefix [(9, 2), (2, 9)],
  .pool [(11, 5), (31, 9), (27, 10), (22, 11), (10, 22), (26, 26), (5, 27), (9, 31)],
  .pool [(18, 5), (5, 9), (11, 18), (9, 20)],
  .grow .site,
  .pool [(32, 5), (5, 9), (31, 18), (26, 23), (27, 26), (23, 27), (9, 31), (18, 32)],
  .pool [(9, 5), (26, 9), (20, 20), (5, 27)],
  .pool [(23, 5), (5, 9), (9, 22), (22, 27)],
  .pool [(5, 5), (9, 9), (27, 23), (23, 27)],
  .site,
  .site,
  .prefix [(11, 5), (5, 11)],
  .pool [(35, 5), (29, 11), (23, 17), (22, 18), (18, 22), (11, 23), (5, 29), (17, 35)],
  .pool [(23, 5), (11, 11), (5, 23), (18, 35)],
  .pool [(25, 5), (5, 11), (20, 20), (11, 29)],
  .prefix [(11, 5), (5, 11)],
  .prefix [(11, 5), (5, 11)],
  .site,
  .pool [(35, 8), (11, 9), (9, 10), (27, 11), (26, 17), (17, 26), (10, 27), (8, 35)],
  .prefix [(9, 8), (8, 9)],
  .pool [(9, 8), (19, 9), (14, 14), (8, 27)],
  .grow .site,
  .pool [(9, 8), (8, 9), (19, 18), (27, 19), (26, 26), (18, 35)],
  .prefix [(9, 8), (8, 9)],
  .prefix [(9, 8), (8, 9)],
  .prefix [(9, 8), (8, 9)] ]

/-- Level 4 of the census at order 36 and target 12. -/
def census36_12_4 : List Action := [
  .grow .site,
  .pool [(29, 2), (9, 9), (20, 11), (11, 20), (27, 27), (2, 29)],
  .prefix [(11, 2), (9, 9), (2, 11), (27, 27)],
  .prefix [(2, 2), (9, 9)],
  .grow .site,
  .pool [(23, 5), (9, 9), (14, 14), (27, 22), (5, 23), (22, 27)],
  .pool [(23, 5), (31, 9), (14, 14), (5, 23), (27, 27), (9, 31)],
  .prefix [(5, 5), (9, 9)],
  .prefix [(5, 5), (9, 9)],
  .prefix [(5, 5), (9, 9)],
  .grow .site,
  .prefix [(19, 8), (9, 9), (17, 17), (8, 19)],
  .prefix [(26, 8), (9, 9), (17, 17), (8, 26)],
  .prefix [(8, 8), (9, 9)] ]

/-- Level 5 of the census at order 36 and target 12. -/
def census36_12_5 : List Action := [
  .grow (.period 9),
  .prefix [(18, 2), (11, 9), (9, 11), (2, 18)],
  .prefix [(2, 2), (9, 11)],
  .grow (.period 9),
  .prefix [(18, 5), (14, 9), (9, 14), (5, 18)],
  .prefix [(18, 5), (14, 9), (5, 14), (9, 18)],
  .prefix [(5, 5), (9, 14)],
  .pool [(26, 8), (19, 9), (8, 17), (9, 18), (18, 19), (17, 26)],
  .grow (.period 9),
  .prefix [(18, 8), (17, 9), (9, 17), (8, 18)],
  .prefix [(8, 8), (9, 17)] ]

/-- Level 6 of the census at order 36 and target 12. -/
def census36_12_6 : List Action := [
  .grow (.period 9),
  .prefix [(11, 2), (18, 9), (2, 11), (9, 18)],
  .grow (.period 9),
  .prefix [(23, 5), (31, 9), (14, 14), (9, 18), (5, 23), (18, 31)],
  .prefix [(14, 5), (18, 9), (5, 14), (9, 18)],
  .grow (.period 9),
  .prefix [(17, 8), (18, 9), (8, 17), (9, 18)] ]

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

end Erdos361.Certificates.Row0Missing13
