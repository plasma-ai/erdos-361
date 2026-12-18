module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00031 :
    childrenOK (shift 27 9 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 8 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00032 :
    childrenOK (shift 27 9 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 6 10 = true :=
  childrenOK_append check00030 check00031

theorem check00033 :
    childrenOK (shift 27 9 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 16 11 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00034 :
    childrenOK (shift 27 9 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 6 21 = true :=
  childrenOK_append check00032 check00033

theorem check00035 :
    visit (shift 27 9 0) 6 [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00036 :
    visit (shift 27 9 0) 6 [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00035 check00034

theorem check00037 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 5 1 = true :=
  childrenOK_singleton_of_child check00036

theorem check00038 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 5 = true :=
  childrenOK_append check00029 check00037

theorem check00039 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 6 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00040 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 6 = true :=
  childrenOK_append check00038 check00039

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
