module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00021 :
    childrenOK (shift 27 9 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 5 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00022 :
    childrenOK (shift 27 9 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 8 16 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00023 :
    childrenOK (shift 27 9 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 5 19 = true :=
  childrenOK_append check00021 check00022

theorem check00024 :
    childrenOK (shift 27 9 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 24 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00025 :
    childrenOK (shift 27 9 0) [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 6 5 22 = true :=
  childrenOK_append check00023 check00024

theorem check00026 :
    visit (shift 27 9 0) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00027 :
    visit (shift 27 9 0) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00026 check00025

theorem check00028 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 4 1 = true :=
  childrenOK_singleton_of_child check00027

theorem check00029 :
    childrenOK (shift 27 9 0) [] (masks 27 (markedSeed 0)) 7 1 4 = true :=
  childrenOK_append check00020 check00028

theorem check00030 :
    childrenOK (shift 27 9 0) [5] (adjoin 27 5 (masks 27 (markedSeed 0))) 6 6 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
