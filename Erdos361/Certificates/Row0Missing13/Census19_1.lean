module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 19 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 19 and target 1. -/
def census19_1_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 19 and target 1. -/
def census19_1_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .pool [(18, 14), (17, 17), (14, 18)],
  .grow .site,
  .pool [(18, 16), (17, 17), (16, 18)],
  .prefix [(17, 17)] ]

/-- Level 2 of the census at order 19 and target 1. -/
def census19_1_2 : List Action := [
  .pool [(4, 2), (3, 3), (2, 4)],
  .grow (.matching [(2, 4)]),
  .pool [(12, 2), (7, 7), (2, 12)],
  .pool [(12, 2), (11, 11), (2, 12)],
  .prefix [(2, 2)],
  .pool [(2, 2), (17, 15), (15, 17)],
  .prefix [(2, 2)],
  .pool [(15, 3), (4, 4), (3, 15)],
  .grow (.matching [(3, 6)]),
  .pool [(3, 3), (16, 8), (8, 16)],
  .pool [(3, 3), (16, 9), (9, 16)],
  .pool [(3, 3), (16, 15), (15, 16)],
  .prefix [(3, 3)],
  .grow (.matching [(4, 4)]),
  .pool [(14, 4), (9, 9), (4, 14)],
  .pool [(4, 4), (15, 11), (11, 15)],
  .prefix [(4, 4)],
  .pool [(17, 4), (15, 15), (4, 17)],
  .prefix [(4, 4)],
  .grow (.matching [(6, 6)]),
  .grow (.matching [(6, 12)]),
  .grow (.matching [(6, 6)]),
  .prefix [(6, 6)],
  .prefix [(6, 6)],
  .prefix [(6, 6)],
  .grow (.matching [(7, 7)]),
  .prefix [(7, 7)],
  .grow (.matching [(7, 7)]),
  .pool [(14, 7), (12, 12), (7, 14)],
  .prefix [(7, 14)],
  .prefix [(7, 7)],
  .grow (.matching [(8, 8)]),
  .pool [(16, 8), (11, 11), (8, 16)],
  .prefix [(8, 8)],
  .prefix [(8, 16)],
  .pool [(18, 8), (17, 17), (8, 18)],
  .prefix [(8, 8)],
  .grow (.matching [(9, 9)]),
  .pool [(18, 9), (16, 16), (9, 18)],
  .pool [(18, 9), (17, 17), (9, 18)],
  .prefix [(9, 18)],
  .prefix [(11, 11)],
  .prefix [(11, 11)],
  .prefix [(11, 11)],
  .prefix [(12, 12)],
  .prefix [(12, 12)],
  .prefix [(12, 12)],
  .grow (.matching [(15, 15)]),
  .pool [(18, 15), (15, 17), (17, 18)],
  .prefix [(15, 15)] ]

/-- Level 3 of the census at order 19 and target 1. -/
def census19_1_3 : List Action := [
  .prefix [(11, 2), (4, 4), (2, 11)],
  .grow (.matching [(15, 2), (4, 4), (2, 15)]),
  .prefix [(4, 2), (2, 4), (17, 17)],
  .grow (.matching [(9, 3), (6, 6), (3, 9)]),
  .prefix [(6, 3), (3, 6), (16, 16)],
  .grow (.matching [(11, 4), (7, 7), (4, 11)]),
  .prefix [(4, 4), (15, 7), (7, 15)],
  .prefix [(16, 6), (9, 9), (6, 16)],
  .prefix [(17, 6), (9, 9), (6, 17)],
  .prefix [(16, 6), (12, 12), (6, 16)],
  .prefix [(18, 6), (12, 12), (6, 18)],
  .prefix [(16, 6), (15, 15), (6, 16)],
  .prefix [(17, 6), (15, 15), (6, 17)],
  .prefix [(9, 7), (8, 8), (7, 9)],
  .prefix [(11, 7), (8, 8), (7, 11)],
  .prefix [(14, 7), (8, 8), (7, 14)],
  .prefix [(7, 7), (12, 11), (11, 12)],
  .prefix [(15, 7), (11, 11), (7, 15)],
  .prefix [(16, 8), (9, 9), (8, 16)],
  .grow (.matching [(17, 8), (9, 9), (8, 17)]),
  .prefix [(9, 8), (8, 9), (18, 18)],
  .prefix [(17, 9), (9, 14), (14, 17)],
  .prefix [(18, 9), (9, 14), (14, 18)],
  .grow (.matching [(17, 15), (16, 16), (15, 17)]),
  .prefix [(18, 15), (16, 16), (15, 18)] ]

/-- Level 4 of the census at order 19 and target 1. -/
def census19_1_4 : List Action := [
  .grow (.width 1 163861),
  .grow (.width 1 66121),
  .grow (.width 1 34961),
  .grow (.width 1 393985),
  .grow (.width 1 491521) ]

/-- The levels of the census at order 19 and target 1. -/
def census19_1 : List (List Action) := [census19_1_0, census19_1_1, census19_1_2, census19_1_3, census19_1_4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 19 and target 1. -/
theorem census19_1_ok : CensusKernel.check 19 1 [34961, 66121, 163861, 393985, 491521] census19_1 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
