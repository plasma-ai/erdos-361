module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00028 :
    childrenOK (shift 27 3 0) [6] (adjoin 27 6 (masks 27 (markedSeed 0))) 6 7 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00029 :
    childrenOK (shift 27 3 0) [6] (adjoin 27 6 (masks 27 (markedSeed 0))) 6 14 13 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00030 :
    childrenOK (shift 27 3 0) [6] (adjoin 27 6 (masks 27 (markedSeed 0))) 6 7 20 = true :=
  childrenOK_append check00028 check00029

theorem check00031 :
    visit (shift 27 3 0) 7 [6] (adjoin 27 6 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00032 :
    visit (shift 27 3 0) 7 [6] (adjoin 27 6 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00031 check00030

theorem check00033 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 6 1 = true :=
  childrenOK_singleton_of_child check00032

theorem check00034 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 6 = true :=
  childrenOK_append check00027 check00033

theorem check00035 :
    childrenOK (shift 27 3 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 8 14 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00036 :
    childrenOK (shift 27 3 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 22 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00037 :
    childrenOK (shift 27 3 0) [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 6 8 19 = true :=
  childrenOK_append check00035 check00036

theorem check00038 :
    visit (shift 27 3 0) 8 [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00039 :
    visit (shift 27 3 0) 8 [7] (adjoin 27 7 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00038 check00037

theorem check00040 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 7 1 = true :=
  childrenOK_singleton_of_child check00039

theorem check00041 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 7 = true :=
  childrenOK_append check00034 check00040

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
