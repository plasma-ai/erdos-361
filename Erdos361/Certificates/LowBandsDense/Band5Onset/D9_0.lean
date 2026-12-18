module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound

/-! # Exact Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- Onset witnesses, order 9, part 0. -/
def entries9_0 : List Entry := [
  ((9, 3, 0, 5), none),
  ((9, 3, 0, 33), none),
  ((9, 3, 0, 257), none),
  ((9, 3, 2, 5), none),
  ((9, 3, 5, 33), none),
  ((9, 3, 8, 257), none),
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The witnesses for order 9, part 0, pass the exact check. -/
theorem checked9_0 : entries9_0.all entryOK = true := by
  decide +kernel

end Erdos361.Certificates.Band5Onset
