module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00017 :
    childrenOK (shift 26 2 0) [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 6 7 12 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00018 :
    childrenOK (shift 26 2 0) [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 6 5 14 = true :=
  childrenOK_append check00016 check00017

theorem check00019 :
    childrenOK (shift 26 2 0) [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 6 19 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00020 :
    childrenOK (shift 26 2 0) [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 6 5 21 = true :=
  childrenOK_append check00018 check00019

theorem check00021 :
    visit (shift 26 2 0) 5 [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00022 :
    visit (shift 26 2 0) 5 [4] (adjoin 26 4 (masks 26 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00021 check00020

theorem check00023 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 4 1 = true :=
  childrenOK_singleton_of_child check00022

theorem check00024 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 4 = true :=
  childrenOK_append check00015 check00023

theorem check00025 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 6 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00026 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 7 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00027 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 6 2 = true :=
  childrenOK_append check00025 check00026

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
