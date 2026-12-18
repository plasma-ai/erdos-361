module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 25 5 0) [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 5 2 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 25 5 0) [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 5 9 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 25 5 0) [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 5 2 15 = true :=
  childrenOK_append check00000 check00001

theorem check00003 :
    childrenOK (shift 25 5 0) [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 5 17 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00004 :
    childrenOK (shift 25 5 0) [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 5 2 23 = true :=
  childrenOK_append check00002 check00003

theorem check00005 :
    visit (shift 25 5 0) 2 [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00006 :
    visit (shift 25 5 0) 2 [1] (adjoin 25 1 (masks 25 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00005 check00004

theorem check00007 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00006

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
