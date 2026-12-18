module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeepPrime

/-! # The width tables at the composite deep ramp orders -/

@[expose] public section

namespace Erdos361.Row20.DeepPrime

open TripledPrime

/-- The width tables apply at the order-sixteen heights. -/
theorem width_checks16 : WidthChecks 16 (height 16) := by
  constructor <;> decide +kernel

/-- The width tables apply at the order-eighteen heights. -/
theorem width_checks18 : WidthChecks 18 (height 18) := by
  constructor <;> decide +kernel

/-- The width tables apply at the order-twenty-four heights. -/
theorem width_checks24 : WidthChecks 24 (height 24) := by
  constructor <;> decide +kernel

end Erdos361.Row20.DeepPrime
