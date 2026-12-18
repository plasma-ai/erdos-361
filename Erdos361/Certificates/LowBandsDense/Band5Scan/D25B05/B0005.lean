module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00041 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 16 9 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00042 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 24 = true :=
  childrenOK_append check00040 check00041

theorem check00043 :
    visit (shift 25 5 0) 1 [] (masks 25 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00044 :
    visit (shift 25 5 0) 1 [] (masks 25 (markedSeed 0)) 7 = true :=
  visit_of_node_check check00043 check00042

theorem check00045 :
    visit (shift 25 5 1) 1 [] (masks 25 (markedSeed 1)) 6 = true := by
  decide +kernel

theorem check00046 :
    childrenOK (shift 25 5 2) [] (masks 25 (markedSeed 2)) 5 1 4 = true := by
  decide +kernel

theorem check00047 :
    childrenOK (shift 25 5 2) [] (masks 25 (markedSeed 2)) 5 5 4 = true := by
  decide +kernel

theorem check00048 :
    childrenOK (shift 25 5 2) [] (masks 25 (markedSeed 2)) 5 1 8 = true :=
  childrenOK_append check00046 check00047

theorem check00049 :
    childrenOK (shift 25 5 2) [] (masks 25 (markedSeed 2)) 5 9 16 = true := by
  decide +kernel

theorem check00050 :
    childrenOK (shift 25 5 2) [] (masks 25 (markedSeed 2)) 5 1 24 = true :=
  childrenOK_append check00048 check00049

theorem check00051 :
    visit (shift 25 5 2) 1 [] (masks 25 (markedSeed 2)) 0 = true := by
  decide +kernel

theorem check00052 :
    visit (shift 25 5 2) 1 [] (masks 25 (markedSeed 2)) 6 = true :=
  visit_of_node_check check00051 check00050

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
