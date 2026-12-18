module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00006 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 11 16 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00007 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 24 = true :=
  childrenOK_append check00005 check00006

theorem check00008 :
    visit (shift 27 3 0) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00009 :
    visit (shift 27 3 0) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00008 check00007

theorem check00010 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 2 1 = true :=
  childrenOK_singleton_of_child check00009

theorem check00011 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 2 = true :=
  childrenOK_append check00000 check00010

theorem check00012 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 3 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00013 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 3 = true :=
  childrenOK_append check00011 check00012

theorem check00014 :
    childrenOK (shift 27 3 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 5 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
