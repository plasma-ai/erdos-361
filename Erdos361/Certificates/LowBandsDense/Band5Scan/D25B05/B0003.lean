module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00026 :
    childrenOK (shift 25 5 0) [4] (adjoin 25 4 (masks 25 (markedSeed 0))) 5 5 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00027 :
    childrenOK (shift 25 5 0) [4] (adjoin 25 4 (masks 25 (markedSeed 0))) 5 12 13 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00028 :
    childrenOK (shift 25 5 0) [4] (adjoin 25 4 (masks 25 (markedSeed 0))) 5 5 20 = true :=
  childrenOK_append check00026 check00027

theorem check00029 :
    visit (shift 25 5 0) 5 [4] (adjoin 25 4 (masks 25 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00030 :
    visit (shift 25 5 0) 5 [4] (adjoin 25 4 (masks 25 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00029 check00028

theorem check00031 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 4 1 = true :=
  childrenOK_singleton_of_child check00030

theorem check00032 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 4 = true :=
  childrenOK_append check00025 check00031

theorem check00033 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 5 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00034 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 6 = true :=
  childrenOK_append check00032 check00033

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
