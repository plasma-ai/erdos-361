module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00017 :
    childrenOK (shift 25 5 0) [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 5 4 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00018 :
    childrenOK (shift 25 5 0) [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 5 7 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00019 :
    childrenOK (shift 25 5 0) [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 5 4 10 = true :=
  childrenOK_append check00017 check00018

theorem check00020 :
    childrenOK (shift 25 5 0) [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 5 14 11 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00021 :
    childrenOK (shift 25 5 0) [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 5 4 21 = true :=
  childrenOK_append check00019 check00020

theorem check00022 :
    visit (shift 25 5 0) 4 [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00023 :
    visit (shift 25 5 0) 4 [3] (adjoin 25 3 (masks 25 (markedSeed 0))) 6 = true :=
  visit_of_node_check check00022 check00021

theorem check00024 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 3 1 = true :=
  childrenOK_singleton_of_child check00023

theorem check00025 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 3 = true :=
  childrenOK_append check00016 check00024

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
