module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00076 :
    childrenOK (shift 26 2 3) [1] (adjoin 26 1 (masks 26 (markedSeed 3))) 5 2 11 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00077 :
    childrenOK (shift 26 2 3) [1] (adjoin 26 1 (masks 26 (markedSeed 3))) 5 13 13 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00078 :
    childrenOK (shift 26 2 3) [1] (adjoin 26 1 (masks 26 (markedSeed 3))) 5 2 24 = true :=
  childrenOK_append check00076 check00077

theorem check00079 :
    visit (shift 26 2 3) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 3))) 0 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00080 :
    visit (shift 26 2 3) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 3))) 6 = true :=
  visit_of_node_check check00079 check00078

theorem check00081 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00080

theorem check00082 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 2 2 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00083 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 3 = true :=
  childrenOK_append check00081 check00082

theorem check00084 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 4 1 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00085 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 4 = true :=
  childrenOK_append check00083 check00084

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
