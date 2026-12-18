module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 18, part 0. -/
def entries18_0 : List Entry := [
  ((18, 6, 0, 133153), some (.split 0 (.dual false 12 [(.shifted [11, 17, 17, 17, 17, 17], 2), (.shifted [11, 11, 11, 11, 17, 17], 1), (.shifted [5, 5, 5, 5, 11, 11], 3), (.box 17, 12), (.box 11, 12), (.box 5, 12), (.sparseHalf 0, 12)]) (.dual false 6 [(.zero [11, 17, 17, 17, 17, 17], 1), (.zero [5, 11, 11, 11, 11, 11], 1), (.zero [5, 5, 5, 5, 5, 17], 1)]))),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 18, part 0, pass the exact check. -/
theorem checked18_0 : entries18_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
