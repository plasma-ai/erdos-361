module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00056 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 10 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00057 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 10 = true :=
  childrenOK_append check00055 check00056

theorem check00058 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 11 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00059 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 12 = true :=
  childrenOK_append check00057 check00058

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
