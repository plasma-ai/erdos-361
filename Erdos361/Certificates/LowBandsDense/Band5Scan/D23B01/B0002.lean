module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00018 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 14 9 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00019 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 22 = true :=
  childrenOK_append check00017 check00018

theorem check00020 :
    visit (shift 23 1 0) 1 [] (masks 23 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00021 :
    visit (shift 23 1 0) 1 [] (masks 23 (markedSeed 0)) 7 = true :=
  visit_of_node_check check00020 check00019

theorem check00022 :
    childrenOK (shift 23 1 1) [] (masks 23 (markedSeed 1)) 5 1 5 = true := by
  decide +kernel

theorem check00023 :
    childrenOK (shift 23 1 1) [] (masks 23 (markedSeed 1)) 5 6 17 = true := by
  decide +kernel

theorem check00024 :
    childrenOK (shift 23 1 1) [] (masks 23 (markedSeed 1)) 5 1 22 = true :=
  childrenOK_append check00022 check00023

theorem check00025 :
    visit (shift 23 1 1) 1 [] (masks 23 (markedSeed 1)) 0 = true := by
  decide +kernel

theorem check00026 :
    visit (shift 23 1 1) 1 [] (masks 23 (markedSeed 1)) 6 = true :=
  visit_of_node_check check00025 check00024

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
