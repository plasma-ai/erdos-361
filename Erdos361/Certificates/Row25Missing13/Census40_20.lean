module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 40 and target 20

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 40 and target 20. -/
def census40_20_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 40 and target 20. -/
def census40_20_1 : List Action := [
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
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(37, 22), (36, 23), (33, 24), (32, 27), (31, 29), (29, 31), (27, 32), (24, 33), (23, 36), (22, 37)],
  .pool [(38, 23), (36, 24), (34, 26), (33, 28), (32, 29), (29, 32), (28, 33), (26, 34), (24, 36), (23, 38)],
  .pool [(37, 24), (34, 27), (33, 29), (32, 31), (31, 32), (29, 33), (27, 34), (24, 37)],
  .pool [(36, 26), (33, 27), (32, 28), (31, 29), (29, 31), (28, 32), (27, 33), (26, 36)],
  .pool [(39, 27), (38, 28), (37, 29), (31, 31), (34, 32), (36, 34), (29, 36), (28, 37), (32, 38), (27, 39)],
  .pool [(37, 28), (34, 29), (33, 31), (31, 33), (29, 34), (28, 37)],
  .pool [(34, 29), (33, 32), (32, 33), (29, 34)],
  .prefix [(31, 31)],
  .site,
  .site ]

/-- Level 2 of the census at order 40 and target 20. -/
def census40_20_2 : List Action := [
  .cosets,
  .cosets,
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
  .pool [(24, 1), (23, 22), (22, 23), (1, 24)],
  .pool [(26, 1), (24, 23), (23, 24), (1, 26)],
  .pool [(24, 1), (31, 24), (27, 27), (1, 32)],
  .pool [(28, 1), (27, 26), (26, 27), (1, 28)],
  .pool [(34, 1), (28, 27), (27, 28), (1, 34)],
  .prefix [(1, 1)],
  .site,
  .site,
  .site,
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(33, 2), (32, 22), (24, 23), (31, 24), (27, 27), (23, 31), (22, 32), (2, 33)],
  .pool [(26, 2), (34, 23), (32, 24), (2, 26), (24, 32), (23, 34)],
  .prefix [(2, 2)],
  .prefix [(2, 2)],
  .pool [(27, 2), (37, 27), (36, 32), (34, 34), (32, 36), (2, 39)],
  .prefix [(2, 2)],
  .site,
  .site,
  .site,
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(34, 3), (32, 21), (26, 22), (31, 23), (28, 24), (24, 26), (23, 28), (22, 31), (21, 32), (3, 34)],
  .pool [(36, 3), (29, 22), (33, 23), (31, 24), (24, 29), (23, 31), (22, 33), (3, 36)],
  .pool [(38, 3), (36, 23), (23, 24), (32, 26), (3, 28), (33, 29), (29, 32), (28, 33), (26, 36), (24, 38)],
  .pool [(24, 3), (34, 24), (32, 29), (31, 31), (29, 32), (3, 39)],
  .pool [(32, 3), (29, 26), (26, 29), (3, 32)],
  .pool [(33, 3), (37, 28), (34, 31), (31, 33), (28, 34), (3, 38)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .site,
  .site,
  .site,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(37, 4), (31, 18), (23, 22), (36, 23), (33, 27), (22, 29), (29, 31), (27, 33), (18, 36), (4, 37)],
  .pool [(39, 4), (38, 19), (29, 21), (24, 23), (36, 24), (23, 29), (34, 34), (19, 36), (4, 38), (21, 39)],
  .pool [(38, 4), (33, 21), (36, 22), (34, 23), (27, 24), (24, 27), (22, 33), (23, 34), (21, 36), (4, 38)],
  .pool [(33, 4), (31, 22), (24, 23), (29, 24), (27, 27), (23, 29), (22, 31), (4, 33)],
  .prefix [(4, 4)],
  .pool [(37, 4), (34, 24), (24, 27), (33, 29), (31, 31), (29, 33), (27, 34), (4, 37)],
  .pool [(37, 4), (31, 27), (27, 31), (36, 34), (34, 36), (4, 37)],
  .prefix [(4, 4)],
  .site,
  .site,
  .site ]

/-- Level 3 of the census at order 40 and target 20. -/
def census40_20_3 : List Action := [
  .grow .site,
  .pool [(26, 1), (23, 6), (21, 16), (16, 21), (6, 23), (1, 26)],
  .pool [(36, 1), (23, 6), (34, 21), (31, 22), (28, 23), (26, 26), (21, 28), (1, 31), (22, 34), (6, 36)],
  .site,
  .pool [(26, 1), (23, 6), (6, 23), (1, 26)],
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .site,
  .site,
  .site,
  .prefix [(1, 1)],
  .grow .site,
  .pool [(27, 2), (22, 7), (21, 17), (17, 21), (7, 22), (2, 27)],
  .pool [(26, 2), (36, 7), (24, 19), (33, 21), (7, 24), (19, 26), (2, 33), (21, 36)],
  .pool [(33, 2), (38, 7), (22, 21), (34, 22), (27, 24), (24, 26), (2, 27), (26, 33), (21, 34), (7, 38)],
  .pool [(27, 2), (22, 7), (7, 22), (2, 27)],
  .site,
  .site,
  .pool [(7, 2), (36, 7), (34, 27), (32, 32), (27, 34), (2, 37)],
  .site,
  .site,
  .site,
  .grow .site,
  .cosets,
  .pool [(29, 3), (28, 8), (23, 18), (18, 23), (8, 28), (3, 29)],
  .prefix [(3, 3)],
  .pool [(32, 3), (28, 8), (8, 23), (3, 24), (24, 28), (23, 32)],
  .pool [(32, 3), (3, 8), (31, 24), (29, 29), (24, 31), (8, 37)],
  .pool [(38, 3), (33, 8), (37, 28), (34, 31), (28, 33), (8, 34), (31, 38), (3, 39)],
  .prefix [(3, 3)],
  .prefix [(3, 3)],
  .site,
  .site,
  .site,
  .cosets,
  .grow .site,
  .pool [(4, 4), (36, 9), (23, 18), (31, 22), (27, 23), (18, 27), (22, 31), (9, 36)],
  .pool [(24, 4), (19, 9), (9, 19), (4, 24)],
  .pool [(22, 4), (24, 9), (4, 22), (27, 23), (9, 24), (23, 27)],
  .site,
  .pool [(34, 4), (24, 9), (31, 24), (29, 29), (4, 31), (9, 34)],
  .pool [(31, 4), (9, 9), (27, 27), (4, 31)],
  .prefix [(4, 4)],
  .site,
  .site ]

/-- Level 4 of the census at order 40 and target 20. -/
def census40_20_4 : List Action := [
  .pool [(31, 1), (26, 6), (23, 11), (21, 16), (16, 21), (11, 23), (6, 26), (1, 31)],
  .pool [(26, 1), (23, 6), (21, 11), (11, 21), (6, 23), (1, 26)],
  .site,
  .prefix [(1, 1)],
  .prefix [(1, 1)],
  .site,
  .site,
  .pool [(32, 2), (27, 7), (22, 12), (21, 17), (17, 21), (12, 22), (7, 27), (2, 32)],
  .prefix [(2, 2), (7, 7), (19, 12), (12, 19)],
  .prefix [(21, 2), (12, 7), (7, 12), (2, 21)],
  .prefix [(22, 2), (12, 7), (7, 12), (2, 22)],
  .site,
  .prefix [(2, 2)],
  .site,
  .prefix [(3, 3)],
  .pool [(28, 3), (23, 8), (18, 13), (13, 18), (8, 23), (3, 28)],
  .prefix [(23, 3), (13, 8), (8, 13), (3, 23)],
  .site,
  .prefix [(3, 3)],
  .site,
  .pool [(29, 4), (24, 9), (19, 14), (14, 19), (9, 24), (4, 29)],
  .prefix [(4, 4)],
  .prefix [(24, 4), (14, 9), (9, 14), (4, 24)],
  .prefix [(9, 4), (27, 9), (4, 14), (14, 27)],
  .prefix [(4, 4)],
  .site ]

/-- The levels of the census at order 40 and target 20. -/
def census40_20 : List (List Action) := [census40_20_0, census40_20_1, census40_20_2, census40_20_3, census40_20_4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 40 and target 20. -/
theorem census40_20_ok : CensusKernel.check 40 20 [] census40_20 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
