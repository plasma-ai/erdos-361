module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0002

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00310 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 1 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00311 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 2 2 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00312 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 3 = true :=
  childrenOK_append check00310 check00311

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
