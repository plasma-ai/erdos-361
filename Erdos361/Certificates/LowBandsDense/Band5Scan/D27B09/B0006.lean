module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00058 :
    childrenOK (shift 27 9 1) [2] (adjoin 27 2 (masks 27 (markedSeed 1))) 5 14 13 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00059 :
    childrenOK (shift 27 9 1) [2] (adjoin 27 2 (masks 27 (markedSeed 1))) 5 3 24 = true :=
  childrenOK_append check00057 check00058

theorem check00060 :
    visit (shift 27 9 1) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 1))) 0 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00061 :
    visit (shift 27 9 1) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 1))) 6 = true :=
  visit_of_node_check check00060 check00059

theorem check00062 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00061

theorem check00063 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 2 = true :=
  childrenOK_append check00056 check00062

theorem check00064 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 3 1 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00065 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 3 = true :=
  childrenOK_append check00063 check00064

theorem check00066 :
    childrenOK (shift 27 9 1) [4] (adjoin 27 4 (masks 27 (markedSeed 1))) 5 5 11 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00067 :
    childrenOK (shift 27 9 1) [4] (adjoin 27 4 (masks 27 (markedSeed 1))) 5 16 11 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00068 :
    childrenOK (shift 27 9 1) [4] (adjoin 27 4 (masks 27 (markedSeed 1))) 5 5 22 = true :=
  childrenOK_append check00066 check00067

theorem check00069 :
    visit (shift 27 9 1) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 1))) 0 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00070 :
    visit (shift 27 9 1) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 1))) 6 = true :=
  visit_of_node_check check00069 check00068

theorem check00071 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 4 1 = true :=
  childrenOK_singleton_of_child check00070

theorem check00072 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 4 = true :=
  childrenOK_append check00065 check00071

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
