module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 24 12 0) [1] (adjoin 24 1 (masks 24 (markedSeed 0))) 5 2 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 24 12 0) [1] (adjoin 24 1 (masks 24 (markedSeed 0))) 5 7 17 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 24 12 0) [1] (adjoin 24 1 (masks 24 (markedSeed 0))) 5 2 22 = true :=
  childrenOK_append check00000 check00001

theorem check00003 :
    visit (shift 24 12 0) 2 [1] (adjoin 24 1 (masks 24 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00004 :
    visit (shift 24 12 0) 2 [1] (adjoin 24 1 (masks 24 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00003 check00002

theorem check00005 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00004

theorem check00006 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 2 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00007 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 2 = true :=
  childrenOK_append check00005 check00006

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
