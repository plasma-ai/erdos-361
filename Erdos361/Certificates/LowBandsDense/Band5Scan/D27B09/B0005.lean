module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00050 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 11 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00051 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 18 = true :=
  childrenOK_append check00049 check00050

theorem check00052 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 19 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00053 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 26 = true :=
  childrenOK_append check00051 check00052

theorem check00054 :
    visit (shift 27 9 0) 1 [] (masks 27 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00055 :
    visit (shift 27 9 0) 1 [] (masks 27 (markedSeed 0)) 8 = true :=
  visit_of_node_check check00054 check00053

theorem check00056 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 1 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00057 :
    childrenOK (shift 27 9 1) [2] (adjoin 27 2 (masks 27 (markedSeed 1))) 5 3 11 = true := by
  rw [shift_eq_cached001]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
