module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00008 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 9 6 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00009 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 11 = true :=
  childrenOK_append check00007 check00008

theorem check00010 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 15 11 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00011 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 22 = true :=
  childrenOK_append check00009 check00010

theorem check00012 :
    visit (shift 26 2 0) 4 [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00013 :
    visit (shift 26 2 0) 4 [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00012 check00011

theorem check00014 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 3 1 = true :=
  childrenOK_singleton_of_child check00013

theorem check00015 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 3 = true :=
  childrenOK_append check00000 check00014

theorem check00016 :
    childrenOK (shift 26 2 0) [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 6 5 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
