module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00058 :
    childrenOK (shift 27 3 2) [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 5 4 6 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00059 :
    childrenOK (shift 27 3 2) [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 5 2 8 = true :=
  childrenOK_append check00057 check00058

theorem check00060 :
    childrenOK (shift 27 3 2) [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 5 10 17 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00061 :
    childrenOK (shift 27 3 2) [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 5 2 25 = true :=
  childrenOK_append check00059 check00060

theorem check00062 :
    visit (shift 27 3 2) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 0 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00063 :
    visit (shift 27 3 2) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 2))) 6 = true :=
  visit_of_node_check check00062 check00061

theorem check00064 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00063

theorem check00065 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 2 2 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00066 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 3 = true :=
  childrenOK_append check00064 check00065

theorem check00067 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 4 1 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00068 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 4 = true :=
  childrenOK_append check00066 check00067

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
