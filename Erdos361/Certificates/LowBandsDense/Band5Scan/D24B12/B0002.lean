module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00017 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 7 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00018 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 7 = true :=
  childrenOK_append check00016 check00017

theorem check00019 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 8 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00020 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 9 = true :=
  childrenOK_append check00018 check00019

theorem check00021 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 10 14 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00022 :
    childrenOK (shift 24 12 0) [] (masks 24 (markedSeed 0)) 6 1 23 = true :=
  childrenOK_append check00020 check00021

theorem check00023 :
    visit (shift 24 12 0) 1 [] (masks 24 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00024 :
    visit (shift 24 12 0) 1 [] (masks 24 (markedSeed 0)) 7 = true :=
  visit_of_node_check check00023 check00022

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
