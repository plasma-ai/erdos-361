module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00008 :
    childrenOK (shift 25 5 0) [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 5 3 4 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00009 :
    childrenOK (shift 25 5 0) [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 5 7 6 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00010 :
    childrenOK (shift 25 5 0) [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 5 3 10 = true :=
  childrenOK_append check00008 check00009

theorem check00011 :
    childrenOK (shift 25 5 0) [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 5 13 12 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00012 :
    childrenOK (shift 25 5 0) [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 5 3 22 = true :=
  childrenOK_append check00010 check00011

theorem check00013 :
    visit (shift 25 5 0) 3 [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00014 :
    visit (shift 25 5 0) 3 [2] (adjoin 25 2 (masks 25 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00013 check00012

theorem check00015 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00014

theorem check00016 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 2 = true :=
  childrenOK_append check00007 check00015

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
