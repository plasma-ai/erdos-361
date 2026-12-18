module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Missing-thirteen census at order 17 and target 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- Level 0 of the census at order 17 and target 1. -/
def census17_1_0 : List Action := [
  .grow .site ]

/-- Level 1 of the census at order 17 and target 1. -/
def census17_1_1 : List Action := [
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .grow .site,
  .pool [(15, 12), (12, 15)],
  .grow .site,
  .pool [(16, 15), (15, 16)] ]

/-- Level 2 of the census at order 17 and target 1. -/
def census17_1_2 : List Action := [
  .grow (.matching [(3, 2), (2, 3)]),
  .grow (.matching [(4, 2), (2, 4)]),
  .prefix [(5, 2), (2, 5)],
  .prefix [(10, 2), (2, 10)],
  .prefix [(2, 2), (15, 15)],
  .prefix [(4, 3), (3, 4)],
  .grow (.matching [(7, 3), (3, 7)]),
  .grow (.matching [(8, 3), (3, 8)]),
  .prefix [(10, 3), (3, 10)],
  .grow (.matching [(11, 3), (3, 11)]),
  .prefix [(3, 3), (14, 14)],
  .grow (.matching [(8, 4), (4, 8)]),
  .prefix [(11, 4), (4, 11)],
  .prefix [(12, 4), (4, 12)],
  .prefix [(15, 4), (4, 15)],
  .grow (.matching [(7, 5), (5, 7)]),
  .grow (.matching [(11, 5), (5, 11)]),
  .prefix [(5, 5), (12, 12)],
  .prefix [(14, 5), (5, 14)],
  .prefix [(16, 5), (5, 16)],
  .grow (.matching [(8, 7), (7, 8)]),
  .grow (.matching [(7, 7), (10, 10)]),
  .prefix [(12, 7), (7, 12)],
  .prefix [(16, 7), (7, 16)],
  .prefix [(12, 8), (8, 12)],
  .prefix [(14, 8), (8, 14)],
  .grow (.matching [(15, 8), (8, 15)]),
  .prefix [(16, 8), (8, 16)],
  .prefix [(11, 10), (10, 11)],
  .prefix [(12, 10), (10, 12)],
  .prefix [(14, 11), (11, 14)],
  .prefix [(16, 11), (11, 16)],
  .grow (.matching [(15, 14), (14, 15)]),
  .prefix [(16, 14), (14, 16)] ]

/-- Level 3 of the census at order 17 and target 1. -/
def census17_1_3 : List Action := [
  .grow (.width 1 29),
  .grow (.width 1 32789),
  .grow (.width 1 1161),
  .grow (.width 1 16649),
  .grow (.width 1 18441),
  .grow (.width 1 4369),
  .grow (.width 1 4257),
  .grow (.width 1 67617),
  .grow (.width 1 65921),
  .grow (.width 1 5249),
  .grow (.width 1 98561),
  .grow (.width 1 114689) ]

/-- The levels of the census at order 17 and target 1. -/
def census17_1 : List (List Action) := [census17_1_0, census17_1_1, census17_1_2, census17_1_3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel check at order 17 and target 1. -/
theorem census17_1_ok : CensusKernel.check 17 1 [29, 1161, 4257, 4369, 5249, 16649, 18441, 32789, 65921, 67617, 98561, 114689] census17_1 = true := by
  decide +kernel

end Erdos361.Certificates.Row0Missing13
