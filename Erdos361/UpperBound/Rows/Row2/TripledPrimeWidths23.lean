module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps

/-! # The order-23 width tables at the fixed Row 2 heights -/

@[expose] public section

namespace Erdos361.Row2

open Row20.TripledPrime

/-- The fixed Row 2 heights at order 23: the rough height for one and two copies
and the shortened height for more copies. -/
def height23 (k : ℕ) : ℚ := if k ≤ 2 then k * (87 / 250) else k * (2244448296193 / 6973125000000)

/-- The existing width tables apply at the order-23 fixed heights. -/
theorem width_checks23 : WidthChecks 23 height23 := by
  constructor <;> decide +kernel

end Erdos361.Row2
