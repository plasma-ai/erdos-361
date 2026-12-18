module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 27 and target 9

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- Level 0 of the census at order 27 and target 9. -/
def census27_9_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 27 and target 9. -/
def census27_9_1 : List Action := [
  .grow .site,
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
  .pool [(26, 17), (25, 20), (20, 22), (24, 24), (17, 25), (22, 26)],
  .pool [(20, 19), (19, 20)],
  .pool [(22, 20), (20, 22)],
  .site,
  .pool [(24, 23), (23, 24)] ]

/-- Level 2 of the census at order 27 and target 9. -/
def census27_9_2 : List Action := [
  .grow .site,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(23, 1), (1, 15), (22, 22), (15, 23)],
  .pool [(1, 1), (26, 16), (25, 22), (24, 24), (16, 25), (22, 26)],
  .prefix [(1, 1), (19, 19)],
  .prefix [(20, 1), (1, 20)],
  .prefix [(22, 1), (1, 22)],
  .pool [(1, 1), (25, 23), (24, 24), (23, 25)],
  .prefix [(1, 1), (24, 24)],
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(22, 2), (2, 15), (20, 20), (15, 22)],
  .prefix [(19, 2), (2, 19)],
  .pool [(2, 2), (24, 20), (22, 22), (20, 24)],
  .prefix [(22, 2), (2, 22)],
  .pool [(2, 2), (25, 23), (24, 24), (23, 25)],
  .prefix [(2, 2), (24, 24)],
  .cosets,
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .pool [(26, 4), (17, 13), (22, 17), (13, 20), (20, 22), (4, 26)],
  .pool [(26, 4), (15, 15), (19, 19), (4, 20), (20, 23), (23, 26)],
  .pool [(17, 4), (22, 17), (20, 20), (4, 26)],
  .site,
  .prefix [(20, 4), (4, 20)],
  .prefix [(4, 4), (22, 22)],
  .prefix [(4, 4), (23, 23)],
  .cosets,
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(5, 5), (22, 17), (20, 20), (17, 22)],
  .prefix [(5, 5), (19, 19)],
  .prefix [(20, 5), (5, 20)],
  .site,
  .prefix [(23, 5), (5, 23)],
  .grow .site,
  .cosets,
  .cosets,
  .cosets,
  .cosets,
  .pool [(26, 7), (25, 17), (17, 20), (24, 24), (20, 25), (7, 26)],
  .pool [(23, 7), (7, 19), (20, 20), (19, 23)],
  .prefix [(7, 7), (20, 20)],
  .prefix [(23, 7), (7, 23)],
  .site ]

/-- Level 3 of the census at order 27 and target 9. -/
def census27_9_3 : List Action := [
  .pool [(20, 1), (19, 2), (2, 10), (10, 11), (11, 19), (1, 20)],
  .pool [(20, 1), (11, 2), (19, 11), (15, 15), (2, 19), (1, 20)],
  .pool [(15, 1), (14, 2), (26, 13), (2, 14), (1, 15), (13, 26)],
  .cosets,
  .pool [(22, 1), (15, 2), (2, 15), (1, 22)],
  .prefix [(2, 1), (1, 2)],
  .pool [(24, 1), (20, 2), (2, 20), (1, 24)],
  .pool [(2, 1), (1, 2), (25, 22), (22, 25)],
  .pool [(2, 1), (1, 2), (26, 23), (25, 24), (24, 25), (23, 26)],
  .pool [(2, 1), (1, 2), (25, 24), (24, 25)],
  .prefix [(2, 1), (1, 2)],
  .grow .site,
  .pool [(16, 1), (5, 5), (1, 11), (11, 22)],
  .pool [(19, 1), (5, 5), (1, 14), (14, 19)],
  .pool [(22, 1), (16, 5), (5, 16), (1, 22)],
  .prefix [(5, 1), (1, 5)],
  .prefix [(5, 1), (1, 5)],
  .site,
  .prefix [(5, 1), (1, 5)],
  .cosets,
  .cosets,
  .pool [(4, 2), (2, 4), (25, 10), (23, 19), (19, 23), (10, 25)],
  .pool [(22, 2), (20, 4), (4, 11), (11, 13), (13, 20), (2, 22)],
  .pool [(4, 2), (20, 4), (13, 13), (2, 22)],
  .site,
  .prefix [(4, 2), (2, 4)],
  .prefix [(4, 2), (2, 4)],
  .prefix [(4, 2), (2, 4)],
  .pool [(8, 4), (4, 8), (23, 11), (19, 15), (15, 19), (11, 23)],
  .pool [(26, 4), (22, 8), (8, 13), (13, 17), (17, 22), (4, 26)],
  .pool [(26, 4), (8, 8), (23, 15), (19, 19), (15, 23), (4, 26)],
  .pool [(8, 4), (22, 8), (17, 17), (4, 26)],
  .prefix [(8, 4), (4, 8)],
  .prefix [(8, 4), (4, 8)],
  .pool [(25, 4), (8, 8), (23, 23), (4, 25)],
  .site,
  .site,
  .pool [(7, 5), (5, 7), (20, 10), (10, 20)],
  .grow .site,
  .pool [(23, 5), (7, 7), (5, 16), (16, 23)],
  .site,
  .prefix [(7, 5), (5, 7)],
  .grow .site,
  .pool [(25, 7), (8, 8), (7, 17), (17, 25)],
  .prefix [(8, 7), (7, 8)],
  .site,
  .prefix [(8, 7), (7, 8)] ]

/-- Level 4 of the census at order 27 and target 9. -/
def census27_9_4 : List Action := [
  .pool [(23, 1), (19, 5), (14, 10), (1, 14), (5, 19), (10, 23)],
  .prefix [(19, 1), (10, 5), (1, 10), (5, 19)],
  .prefix [(5, 1), (1, 5)],
  .prefix [(5, 1), (1, 5)],
  .pool [(25, 5), (23, 7), (16, 14), (5, 16), (7, 23), (14, 25)],
  .prefix [(7, 5), (5, 7)],
  .prefix [(23, 5), (14, 7), (5, 14), (7, 23)],
  .prefix [(7, 5), (5, 7)],
  .pool [(26, 7), (25, 8), (17, 16), (7, 17), (8, 25), (16, 26)],
  .prefix [(8, 7), (7, 8)],
  .prefix [(25, 7), (16, 8), (7, 16), (8, 25)],
  .prefix [(8, 7), (7, 8)] ]

/-- The levels of the census at order 27 and target 9. -/
def census27_9 : List (List Action) := [census27_9_0, census27_9_1, census27_9_2, census27_9_3, census27_9_4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 27 and target 9. -/
theorem census27_9_ok : CensusKernel.check 27 9 [] census27_9 = true := by
  decide +kernel

end Erdos361.Certificates.Row25Missing13
