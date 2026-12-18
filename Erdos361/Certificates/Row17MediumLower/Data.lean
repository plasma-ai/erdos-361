module

public import Erdos361.Certificates.Row17MediumLower.Checker

/-! # Generated checks for lower middle-minimum cutoffs in Row 17 -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumLower

/-- The mixed support rates at every quotient order from seven through twenty-seven. -/
theorem allOrders_ok : (List.range' 7 21).all orderOK = true := by decide +kernel

/-- The small fourfold orders pass the common support bound. -/
theorem fourfold_ok : fourfoldOK = true := by decide +kernel

/-- The two window bounds when the fourfold quotient stays fixed. -/
theorem boundedFour_ok : rectangleOK (.ofFrac 37 56) (.ofFrac 2 7) = true := by decide +kernel

/-- A mixed quotient of order at least 28 passes the corner checks. -/
theorem largeMixed_ok : rectangleOK (.ofFrac 9 14) (.ofFrac 29 84) = true := by decide +kernel

/-- The mixed bound at the lower cutoff and joining minimum. -/
theorem joinLow_ok : cornerOK (.ofFrac 37 56) (.ofFrac 2 7) (.ofFrac 7 66) (.ofFrac 13 36) = true :=
  by decide +kernel

/-- The mixed bound at the upper cutoff and joining minimum. -/
theorem joinHigh_ok : cornerOK (.ofFrac 37 56) (.ofFrac 2 7) (.ofFrac 7 66) (.ofFrac 3 8) = true :=
  by decide +kernel

end Erdos361.Certificates.Row17MediumLower
