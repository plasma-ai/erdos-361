module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps

/-! # The order-29 width tables at the fixed Row 2 heights -/

@[expose] public section

namespace Erdos361.Row2

open Row20.TripledPrime

/-- The fixed Row 2 heights at order 29: half the complement of the cutoff for one
copy and the shortened height for more copies. -/
def height29 (k : ℕ) : ℚ := if k = 1 then 2159 / 6160 else k * (15619201657573 / 48811875000000)

/-- The existing width tables apply at the order-29 fixed heights. -/
theorem width_checks29 : WidthChecks 29 height29 := by
  constructor <;> decide +kernel

end Erdos361.Row2
