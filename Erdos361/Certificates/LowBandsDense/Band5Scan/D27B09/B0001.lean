module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00010 :
    childrenOK (shift 27 9 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00011 :
    childrenOK (shift 27 9 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 6 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00012 :
    childrenOK (shift 27 9 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 11 = true :=
  childrenOK_append check00010 check00011

theorem check00013 :
    childrenOK (shift 27 9 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 14 13 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00014 :
    childrenOK (shift 27 9 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 24 = true :=
  childrenOK_append check00012 check00013

theorem check00015 :
    visit (shift 27 9 0) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00016 :
    visit (shift 27 9 0) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00015 check00014

theorem check00017 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 2 1 = true :=
  childrenOK_singleton_of_child check00016

theorem check00018 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 2 = true :=
  childrenOK_append check00009 check00017

theorem check00019 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 3 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00020 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 3 = true :=
  childrenOK_append check00018 check00019

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
