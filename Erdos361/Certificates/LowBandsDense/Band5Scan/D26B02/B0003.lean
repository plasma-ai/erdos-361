module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00028 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 8 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00029 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 6 4 = true :=
  childrenOK_append check00027 check00028

theorem check00030 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 10 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00031 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 6 11 = true :=
  childrenOK_append check00029 check00030

theorem check00032 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 17 9 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00033 :
    childrenOK (shift 26 2 0) [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 6 6 20 = true :=
  childrenOK_append check00031 check00032

theorem check00034 :
    visit (shift 26 2 0) 6 [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00035 :
    visit (shift 26 2 0) 6 [5] (adjoin 26 5 (masks 26 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00034 check00033

theorem check00036 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 5 1 = true :=
  childrenOK_singleton_of_child check00035

theorem check00037 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 5 = true :=
  childrenOK_append check00024 check00036

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
