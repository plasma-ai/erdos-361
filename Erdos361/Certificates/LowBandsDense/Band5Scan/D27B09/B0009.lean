module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0008
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00093 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 7 1 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00094 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 7 = true :=
  childrenOK_append check00092 check00093

theorem check00095 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 8 1 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00096 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 8 = true :=
  childrenOK_append check00094 check00095

theorem check00097 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 9 2 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00098 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 10 = true :=
  childrenOK_append check00096 check00097

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
