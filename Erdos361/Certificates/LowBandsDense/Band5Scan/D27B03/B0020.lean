module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0019
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00183 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 5 4 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00184 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 8 = true :=
  childrenOK_append check00182 check00183

theorem check00185 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 9 2 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00186 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 10 = true :=
  childrenOK_append check00184 check00185

theorem check00187 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 11 5 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00188 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 15 = true :=
  childrenOK_append check00186 check00187

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
