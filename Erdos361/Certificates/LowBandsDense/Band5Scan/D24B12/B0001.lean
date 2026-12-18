module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00008 :
    childrenOK (shift 24 12 0) [3] (adjoin 24 3 (masks 24 (markedSeed 0))) 5 4 4 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00009 :
    childrenOK (shift 24 12 0) [3] (adjoin 24 3 (masks 24 (markedSeed 0))) 5 8 16 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00010 :
    childrenOK (shift 24 12 0) [3] (adjoin 24 3 (masks 24 (markedSeed 0))) 5 4 20 = true :=
  childrenOK_append check00008 check00009

theorem check00011 :
    visit (shift 24 12 0) 4 [3] (adjoin 24 3 (masks 24 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00012 :
    visit (shift 24 12 0) 4 [3] (adjoin 24 3 (masks 24 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00011 check00010

theorem check00013 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 3 1 = true :=
  childrenOK_singleton_of_child check00012

theorem check00014 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 3 = true :=
  childrenOK_append check00007 check00013

theorem check00015 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 4 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00016 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 6 = true :=
  childrenOK_append check00014 check00015

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
