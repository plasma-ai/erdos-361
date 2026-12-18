module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0007
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00079 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 16 11 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00080 :
    childrenOK (shift 27 9 1) [] (masks 27 (markedSeed 1)) 6 1 26 = true :=
  childrenOK_append check00078 check00079

theorem check00081 :
    visit (shift 27 9 1) 1 [] (masks 27 (markedSeed 1)) 0 = true := by
  rw [shift_eq_cached001]
  decide +kernel

theorem check00082 :
    visit (shift 27 9 1) 1 [] (masks 27 (markedSeed 1)) 7 = true :=
  visit_of_node_check check00081 check00080

theorem check00083 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 3 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00084 :
    childrenOK (shift 27 9 2) [4] (adjoin 27 4 (masks 27 (markedSeed 2))) 5 5 7 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00085 :
    childrenOK (shift 27 9 2) [4] (adjoin 27 4 (masks 27 (markedSeed 2))) 5 12 15 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00086 :
    childrenOK (shift 27 9 2) [4] (adjoin 27 4 (masks 27 (markedSeed 2))) 5 5 22 = true :=
  childrenOK_append check00084 check00085

theorem check00087 :
    visit (shift 27 9 2) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 2))) 0 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00088 :
    visit (shift 27 9 2) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 2))) 6 = true :=
  visit_of_node_check check00087 check00086

theorem check00089 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 4 1 = true :=
  childrenOK_singleton_of_child check00088

theorem check00090 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 4 = true :=
  childrenOK_append check00083 check00089

theorem check00091 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 5 2 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00092 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 6 = true :=
  childrenOK_append check00090 check00091

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
