module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps
public import Erdos361.UpperBound.Anchors.A15.TripledHeights

import Mathlib.Tactic.IntervalCases

/-! # The width tables at the larger composite Row 2 orders -/

@[expose] public section

namespace Erdos361.Row2

open A15 Row20.TripledPrime Erdos361.Certificates.T6TripledWidths

private theorem ordinary26_0 :
    (ordinaryChunk globalTables 26 3 0).all (ordinaryCapsOK scaleFloor 26 (tripledHeight 26)) = true := by
  decide +kernel

private theorem ordinary26_1 :
    (ordinaryChunk globalTables 26 3 1).all (ordinaryCapsOK scaleFloor 26 (tripledHeight 26)) = true := by
  decide +kernel

private theorem ordinary26_2 :
    (ordinaryChunk globalTables 26 3 2).all (ordinaryCapsOK scaleFloor 26 (tripledHeight 26)) = true := by
  decide +kernel

private theorem ordinary26_3 :
    (ordinaryChunk globalTables 26 3 3).all (ordinaryCapsOK scaleFloor 26 (tripledHeight 26)) = true := by
  decide +kernel

/-- The width tables apply at the order-twenty-six Row 2 heights. -/
theorem width_checks26 : WidthChecks 26 (tripledHeight 26) := by
  constructor
  · refine ordinary_of_chunks 3 4 (by decide +kernel) fun i hi => ?_
    interval_cases i
    exacts [ordinary26_0, ordinary26_1, ordinary26_2, ordinary26_3]
  all_goals decide +kernel

private theorem ordinary32_0 :
    (ordinaryChunk globalTables 32 3 0).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_1 :
    (ordinaryChunk globalTables 32 3 1).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_2 :
    (ordinaryChunk globalTables 32 3 2).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_3 :
    (ordinaryChunk globalTables 32 3 3).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_4 :
    (ordinaryChunk globalTables 32 3 4).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_5 :
    (ordinaryChunk globalTables 32 3 5).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_6 :
    (ordinaryChunk globalTables 32 3 6).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_7 :
    (ordinaryChunk globalTables 32 3 7).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_8 :
    (ordinaryChunk globalTables 32 3 8).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_9 :
    (ordinaryChunk globalTables 32 3 9).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_10 :
    (ordinaryChunk globalTables 32 3 10).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

private theorem ordinary32_11 :
    (ordinaryChunk globalTables 32 3 11).all (ordinaryCapsOK scaleFloor 32 (tripledHeight 32)) = true := by
  decide +kernel

/-- The width tables apply at the order-thirty-two Row 2 heights. -/
theorem width_checks32 : WidthChecks 32 (tripledHeight 32) := by
  constructor
  · refine ordinary_of_chunks 3 12 (by decide +kernel) fun i hi => ?_
    interval_cases i
    exacts [ordinary32_0, ordinary32_1, ordinary32_2, ordinary32_3, ordinary32_4, ordinary32_5, ordinary32_6, ordinary32_7, ordinary32_8, ordinary32_9, ordinary32_10, ordinary32_11]
  all_goals decide +kernel

private theorem ordinary36_0 :
    (ordinaryChunk globalTables 36 3 0).all (ordinaryCapsOK scaleFloor 36 (tripledHeight 36)) = true := by
  decide +kernel

/-- The width tables apply at the order-thirty-six Row 2 heights. -/
theorem width_checks36 : WidthChecks 36 (tripledHeight 36) := by
  constructor
  · refine ordinary_of_chunks 3 1 (by decide +kernel) fun i hi => ?_
    interval_cases i
    exacts [ordinary36_0]
  all_goals decide +kernel

private theorem ordinary38_0 :
    (ordinaryChunk globalTables 38 3 0).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

private theorem ordinary38_1 :
    (ordinaryChunk globalTables 38 3 1).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

private theorem ordinary38_2 :
    (ordinaryChunk globalTables 38 3 2).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

private theorem ordinary38_3 :
    (ordinaryChunk globalTables 38 3 3).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

private theorem ordinary38_4 :
    (ordinaryChunk globalTables 38 3 4).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

private theorem ordinary38_5 :
    (ordinaryChunk globalTables 38 3 5).all (ordinaryCapsOK scaleFloor 38 (tripledHeight 38)) = true := by
  decide +kernel

/-- The width tables apply at the order-thirty-eight Row 2 heights. -/
theorem width_checks38 : WidthChecks 38 (tripledHeight 38) := by
  constructor
  · refine ordinary_of_chunks 3 6 (by decide +kernel) fun i hi => ?_
    interval_cases i
    exacts [ordinary38_0, ordinary38_1, ordinary38_2, ordinary38_3, ordinary38_4, ordinary38_5]
  all_goals decide +kernel

end Erdos361.Row2
