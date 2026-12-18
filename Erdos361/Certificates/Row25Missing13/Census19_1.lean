module

public import Erdos361.Certificates.Row25Missing13.CensusChecker

/-! # Row-25 missing-thirteen census at order 19 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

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
  .pool [(17, 14), (14, 17)],
  .grow .site,
  .pool [(17, 16), (16, 17)] ]

/-- Level 2 of the census at order 19 and target 1. -/
def census19_1_2 : List Action := [
  .prefix [(3, 2), (2, 3)],
  .grow .site,
  .prefix [(7, 2), (2, 7)],
  .prefix [(11, 2), (2, 11)],
  .site,
  .prefix [(2, 2), (15, 15)],
  .prefix [(4, 3), (3, 4)],
  .grow .site,
  .prefix [(8, 3), (3, 8)],
  .prefix [(9, 3), (3, 9)],
  .prefix [(15, 3), (3, 15)],
  .grow .site,
  .prefix [(9, 4), (4, 9)],
  .prefix [(4, 4), (11, 11)],
  .site,
  .prefix [(4, 4), (15, 15)],
  .grow .site,
  .grow .site,
  .grow .site,
  .site,
  .site,
  .grow .site,
  .site,
  .grow .site,
  .pool [(12, 12), (7, 14)],
  .site,
  .grow .site,
  .pool [(11, 11), (8, 16)],
  .site,
  .site,
  .prefix [(17, 8), (8, 17)],
  .grow .site,
  .prefix [(16, 9), (9, 16)],
  .prefix [(17, 9), (9, 17)],
  .site,
  .site,
  .site,
  .site,
  .grow .site,
  .prefix [(17, 15), (15, 17)] ]

/-- Level 3 of the census at order 19 and target 1. -/
def census19_1_3 : List Action := [
  .prefix [(4, 2), (2, 4)],
  .grow (.matching [(4, 2), (2, 4)]),
  .prefix [(4, 2), (2, 4)],
  .grow (.matching [(6, 6), (3, 9)]),
  .prefix [(6, 3), (3, 6)],
  .grow (.matching [(4, 4), (7, 7)]),
  .prefix [(7, 4), (4, 7)],
  .prefix [(9, 6), (6, 9)],
  .prefix [(9, 6), (6, 9)],
  .prefix [(12, 6), (6, 12)],
  .prefix [(12, 12), (6, 18)],
  .prefix [(15, 6), (6, 15)],
  .prefix [(15, 6), (6, 15)],
  .prefix [(8, 7), (7, 8)],
  .prefix [(8, 7), (7, 8)],
  .prefix [(8, 7), (7, 8)],
  .prefix [(11, 7), (7, 11)],
  .prefix [(11, 7), (7, 11)],
  .prefix [(9, 8), (8, 9)],
  .grow (.matching [(8, 8), (9, 9)]),
  .prefix [(9, 8), (8, 9)],
  .prefix [(14, 9), (9, 14)],
  .prefix [(14, 9), (9, 14)],
  .grow (.matching [(16, 15), (15, 16)]),
  .prefix [(16, 15), (15, 16)] ]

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

end Erdos361.Certificates.Row25Missing13
