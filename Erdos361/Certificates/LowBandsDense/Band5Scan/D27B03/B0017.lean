module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0016
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00151 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 4 1 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00152 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 4 = true :=
  childrenOK_append check00150 check00151

theorem check00153 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 5 1 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00154 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 5 = true :=
  childrenOK_append check00152 check00153

theorem check00155 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 6 4 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00156 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 9 = true :=
  childrenOK_append check00154 check00155

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
