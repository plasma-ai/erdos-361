module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00041 :
    childrenOK (shift 27 9 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 8 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00042 :
    childrenOK (shift 27 9 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 16 11 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00043 :
    childrenOK (shift 27 9 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 8 19 = true :=
  childrenOK_append check00041 check00042

theorem check00044 :
    visit (shift 27 9 0) 8 [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00045 :
    visit (shift 27 9 0) 8 [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00044 check00043

theorem check00046 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 7 1 = true :=
  childrenOK_singleton_of_child check00045

theorem check00047 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 7 = true :=
  childrenOK_append check00040 check00046

theorem check00048 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 8 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00049 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 10 = true :=
  childrenOK_append check00047 check00048

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
