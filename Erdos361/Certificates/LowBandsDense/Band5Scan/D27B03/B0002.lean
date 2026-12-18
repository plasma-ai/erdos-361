module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00015 :
    childrenOK (shift 27 3 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 8 19 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00016 :
    childrenOK (shift 27 3 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 5 22 = true :=
  childrenOK_append check00014 check00015

theorem check00017 :
    visit (shift 27 3 0) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00018 :
    visit (shift 27 3 0) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00017 check00016

theorem check00019 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 4 1 = true :=
  childrenOK_singleton_of_child check00018

theorem check00020 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 4 = true :=
  childrenOK_append check00013 check00019

theorem check00021 :
    childrenOK (shift 27 3 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 6 6 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00022 :
    childrenOK (shift 27 3 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 12 15 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00023 :
    childrenOK (shift 27 3 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 6 21 = true :=
  childrenOK_append check00021 check00022

theorem check00024 :
    visit (shift 27 3 0) 6 [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00025 :
    visit (shift 27 3 0) 6 [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00024 check00023

theorem check00026 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 5 1 = true :=
  childrenOK_singleton_of_child check00025

theorem check00027 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 5 = true :=
  childrenOK_append check00020 check00026

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
