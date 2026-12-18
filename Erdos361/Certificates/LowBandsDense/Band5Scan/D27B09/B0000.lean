module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 2 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 5 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 2 4 = true :=
  childrenOK_append check00000 check00001

theorem check00003 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 6 9 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00004 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 2 13 = true :=
  childrenOK_append check00002 check00003

theorem check00005 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 15 12 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00006 :
    childrenOK (shift 27 9 0) [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 6 2 25 = true :=
  childrenOK_append check00004 check00005

theorem check00007 :
    visit (shift 27 9 0) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00008 :
    visit (shift 27 9 0) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00007 check00006

theorem check00009 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 1 = true :=
  childrenOK_singleton_of_child check00008

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
