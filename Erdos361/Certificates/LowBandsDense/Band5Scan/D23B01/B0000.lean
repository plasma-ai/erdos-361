module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 23 1 0) [2] (adjoin 23 2 (masks 23 (markedSeed 0))) 5 3 13 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 23 1 0) [2] (adjoin 23 2 (masks 23 (markedSeed 0))) 5 16 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00003 :
    childrenOK (shift 23 1 0) [2] (adjoin 23 2 (masks 23 (markedSeed 0))) 5 3 20 = true :=
  childrenOK_append check00001 check00002

theorem check00004 :
    visit (shift 23 1 0) 3 [2] (adjoin 23 2 (masks 23 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00005 :
    visit (shift 23 1 0) 3 [2] (adjoin 23 2 (masks 23 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00004 check00003

theorem check00006 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00005

theorem check00007 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 2 = true :=
  childrenOK_append check00000 check00006

theorem check00008 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 3 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00009 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 3 = true :=
  childrenOK_append check00007 check00008

theorem check00010 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 4 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00011 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 4 = true :=
  childrenOK_append check00009 check00010

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
