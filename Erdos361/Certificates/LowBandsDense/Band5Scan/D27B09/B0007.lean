module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00073 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 5 5 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00074 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 9 = true :=
  childrenOK_append check00072 check00073

theorem check00075 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 10 2 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00076 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 11 = true :=
  childrenOK_append check00074 check00075

theorem check00077 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 12 4 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00078 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 15 = true :=
  childrenOK_append check00076 check00077

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
