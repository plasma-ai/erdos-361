module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0014
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00132 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 7 1 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00133 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 7 = true :=
  childrenOK_append check00131 check00132

theorem check00134 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 8 1 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00135 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 8 = true :=
  childrenOK_append check00133 check00134

theorem check00136 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 9 4 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00137 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 12 = true :=
  childrenOK_append check00135 check00136

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
