module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00048 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 12 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00049 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 13 = true :=
  childrenOK_append check00047 check00048

theorem check00050 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 14 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00051 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 21 = true :=
  childrenOK_append check00049 check00050

theorem check00052 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 22 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00053 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 26 = true :=
  childrenOK_append check00051 check00052

theorem check00054 :
    visit (shift 27 3 0) 1 [] (masks 27 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00055 :
    visit (shift 27 3 0) 1 [] (masks 27 (markedSeed 0)) 8 = true :=
  visit_of_node_check check00054 check00053

theorem check00056 :
    visit (shift 27 3 1) 1 [] (masks 27 (markedSeed 1)) 7 = true := by
  decide +kernel

theorem check00057 :
    childrenOK (shift 27 3 2) [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 5 2 2 = true := by
  rw [shift_eq_cached002]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
