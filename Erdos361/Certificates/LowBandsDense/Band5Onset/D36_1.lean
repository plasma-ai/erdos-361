module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 36, part 1. -/
def entries36_1 : List Entry := [
  ((36, 12, 29, 17872065569), some (.dual false 60 [(.closure [29, 29, 29], 10), (.onset 24, 30), (.shifted [17, 27, 27, 27], 12), (.closure [17, 22], 30), (.closure [17, 17, 17], 6), (.onset 12, 30), (.closure [10, 29], 30), (.closure [5, 34], 30), (.closure [5, 5, 5], 10), (.onset 0, 30), (.strip 34, 15), (.box 29, 60), (.box 27, 12), (.strip 27, 12), (.strip 24, 15), (.strip 22, 15), (.box 17, 60), (.strip 12, 15), (.strip 10, 15), (.box 5, 60), (.strip 0, 15)])),
  ((36, 12, 35, 51568975361), some (.dual false 60 [(.closure [35, 35, 35], 10), (.onset 24, 30), (.closure [23, 34], 30), (.closure [22, 35], 30), (.onset 12, 30), (.closure [11, 11, 11], 16), (.closure [10, 23], 18), (.closure [10, 11], 12), (.shifted [9, 9, 9, 23], 12), (.onset 0, 30), (.box 35, 60), (.strip 34, 15), (.strip 24, 15), (.box 23, 60), (.strip 22, 15), (.strip 12, 15), (.box 11, 60), (.strip 10, 15), (.box 9, 12), (.strip 9, 12), (.strip 0, 15)])),
  ((36, 12, 35, 51571072001), some (.dual false 60 [(.closure [34, 35], 30), (.onset 24, 30), (.closure [23, 23, 23], 6), (.closure [22, 23], 30), (.shifted [21, 21, 21, 23], 12), (.onset 12, 30), (.closure [11, 11, 11], 20), (.closure [10, 35], 30), (.onset 0, 30), (.box 35, 60), (.strip 34, 15), (.strip 24, 15), (.box 23, 60), (.strip 22, 15), (.box 21, 12), (.strip 21, 12), (.strip 12, 15), (.box 11, 60), (.strip 10, 15), (.strip 0, 15)])),
  ((36, 12, 35, 60158909441), some (.dual false 60 [(.onset 24, 30), (.closure [23, 34], 30), (.shifted [23, 33, 33, 33], 12), (.closure [23, 23, 35], 9), (.closure [22, 35], 47), (.onset 12, 30), (.closure [11, 11], 17), (.closure [10, 35], 4), (.closure [10, 11], 26), (.onset 0, 30), (.box 35, 60), (.strip 34, 15), (.box 33, 12), (.strip 33, 12), (.strip 24, 15), (.box 23, 60), (.strip 22, 15), (.strip 12, 15), (.box 11, 60), (.strip 10, 15), (.strip 0, 15)])),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 36, part 1, pass the exact check. -/
theorem checked36_1 : entries36_1.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
