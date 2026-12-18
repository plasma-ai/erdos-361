module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0013
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00126 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 3 1 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00127 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 3 = true :=
  childrenOK_append check00125 check00126

theorem check00128 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 4 2 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00129 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 5 = true :=
  childrenOK_append check00127 check00128

theorem check00130 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 6 1 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00131 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 6 = true :=
  childrenOK_append check00129 check00130

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
