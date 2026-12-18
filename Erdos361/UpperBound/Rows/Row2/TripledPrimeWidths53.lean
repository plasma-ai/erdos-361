module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps

import Mathlib.Tactic.IntervalCases

/-! # The order-53 width tables at the fixed Row 2 heights -/

@[expose] public section

namespace Erdos361.Row2.Order53

open Row20.TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The fixed Row 2 heights at order 53, all shortened. -/
def height (k : ℕ) : ℚ := k * (15251455994461 / 48811875000000)

/-- The stored ordinary cores of order 53. -/
def cores : List OrdinaryCore := ordinaryCores.filter fun c => c.key.order == 53

/-- The individual cap checks of one stored core. -/
def capsOK (c : OrdinaryCore) : Bool :=
  (List.range 53).all fun r => capOK scaleFloor c.key.target height (coreSet 53 c.key.support) r ((c.cap r : ℚ) / c.denominator)

private theorem chunk0 : ((cores.drop (3 * 0)).take 3).all capsOK = true := by
  decide +kernel

private theorem chunk1 : ((cores.drop (3 * 1)).take 3).all capsOK = true := by
  decide +kernel

private theorem chunk2 : ((cores.drop (3 * 2)).take 3).all capsOK = true := by
  decide +kernel

private theorem chunk3 : ((cores.drop (3 * 3)).take 3).all capsOK = true := by
  decide +kernel

private theorem chunk4 : ((cores.drop (3 * 4)).take 3).all capsOK = true := by
  decide +kernel

private theorem chunk5 : ((cores.drop (3 * 5)).take 3).all capsOK = true := by
  decide +kernel

/-- The existing width tables apply at the order-53 fixed heights. -/
theorem width_checks : WidthChecks 53 height := by
  constructor
  · change cores.all capsOK = true
    apply all_of_chunks capsOK 3 6 cores (by decide +kernel)
    intro i hi
    interval_cases i
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
  all_goals decide +kernel

end Erdos361.Row2.Order53
