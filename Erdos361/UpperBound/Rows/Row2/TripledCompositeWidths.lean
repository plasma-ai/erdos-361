module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps
public import Erdos361.UpperBound.Anchors.A15.TripledHeights

import Mathlib.Tactic.IntervalCases

/-! # The width tables at the composite Row 2 orders -/

@[expose] public section

namespace Erdos361.Row2

open A15 Row20.TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The width tables apply at the order-sixteen Row 2 heights. -/
theorem width_checks16 : WidthChecks 16 (tripledHeight 16) := by
  constructor <;> decide +kernel

/-- The width tables apply at the order-eighteen Row 2 heights. -/
theorem width_checks18 : WidthChecks 18 (tripledHeight 18) := by
  constructor <;> decide +kernel

/-- The width tables apply at the order-twenty-four Row 2 heights. -/
theorem width_checks24 : WidthChecks 24 (tripledHeight 24) := by
  constructor <;> decide +kernel

private theorem ordinary25_0 :
    (ordinaryChunk globalTables 25 3 0).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_1 :
    (ordinaryChunk globalTables 25 3 1).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_2 :
    (ordinaryChunk globalTables 25 3 2).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_3 :
    (ordinaryChunk globalTables 25 3 3).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_4 :
    (ordinaryChunk globalTables 25 3 4).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_5 :
    (ordinaryChunk globalTables 25 3 5).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_6 :
    (ordinaryChunk globalTables 25 3 6).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_7 :
    (ordinaryChunk globalTables 25 3 7).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_8 :
    (ordinaryChunk globalTables 25 3 8).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

private theorem ordinary25_9 :
    (ordinaryChunk globalTables 25 3 9).all (ordinaryCapsOK scaleFloor 25 (tripledHeight 25)) = true := by
  decide +kernel

/-- The width tables apply at the order-twenty-five Row 2 heights. -/
theorem width_checks25 : WidthChecks 25 (tripledHeight 25) := by
  constructor
  · refine ordinary_of_chunks 3 10 (by decide +kernel) fun i hi => ?_
    interval_cases i
    exacts [ordinary25_0, ordinary25_1, ordinary25_2, ordinary25_3, ordinary25_4, ordinary25_5, ordinary25_6, ordinary25_7, ordinary25_8, ordinary25_9]
  all_goals decide +kernel

end Erdos361.Row2
