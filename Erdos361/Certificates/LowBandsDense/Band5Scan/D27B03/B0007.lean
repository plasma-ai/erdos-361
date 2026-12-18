module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00069 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 5 1 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00070 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 5 = true :=
  childrenOK_append check00068 check00069

theorem check00071 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 6 2 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00072 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 7 = true :=
  childrenOK_append check00070 check00071

theorem check00073 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 8 3 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00074 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 10 = true :=
  childrenOK_append check00072 check00073

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
