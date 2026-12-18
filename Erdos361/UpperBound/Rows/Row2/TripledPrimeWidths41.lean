module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps

/-! # The order-41 width tables at the fixed Row 2 heights -/

@[expose] public section

namespace Erdos361.Row2

open Row20.TripledPrime

/-- The fixed Row 2 heights at order 41, all shortened. -/
def height41 (k : ℕ) : ℚ := k * (15435328826017 / 48811875000000)

/-- The existing width tables apply at the order-41 fixed heights. -/
theorem width_checks41 : WidthChecks 41 height41 := by
  constructor <;> decide +kernel

end Erdos361.Row2
