module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00046 :
    childrenOK (shift 26 2 0) [7] (adjoin 26 7 (masks 26 (markedSeed 0))) 6 11 15 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00047 :
    childrenOK (shift 26 2 0) [7] (adjoin 26 7 (masks 26 (markedSeed 0))) 6 8 18 = true :=
  childrenOK_append check00045 check00046

theorem check00048 :
    visit (shift 26 2 0) 8 [7] (adjoin 26 7 (masks 26 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00049 :
    visit (shift 26 2 0) 8 [7] (adjoin 26 7 (masks 26 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00048 check00047

theorem check00050 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 7 1 = true :=
  childrenOK_singleton_of_child check00049

theorem check00051 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 7 = true :=
  childrenOK_append check00044 check00050

theorem check00052 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 8 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00053 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 8 = true :=
  childrenOK_append check00051 check00052

theorem check00054 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 9 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00055 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 9 = true :=
  childrenOK_append check00053 check00054

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
