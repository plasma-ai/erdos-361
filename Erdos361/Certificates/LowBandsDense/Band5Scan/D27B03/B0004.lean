module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00042 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 8 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00043 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 8 = true :=
  childrenOK_append check00041 check00042

theorem check00044 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 9 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00045 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 10 = true :=
  childrenOK_append check00043 check00044

theorem check00046 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 11 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00047 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 11 = true :=
  childrenOK_append check00045 check00046

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
