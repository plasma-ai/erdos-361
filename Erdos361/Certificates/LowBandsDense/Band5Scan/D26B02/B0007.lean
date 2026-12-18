module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00060 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 13 8 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00061 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 20 = true :=
  childrenOK_append check00059 check00060

theorem check00062 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 21 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00063 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 25 = true :=
  childrenOK_append check00061 check00062

theorem check00064 :
    visit (shift 26 2 0) 1 [] (masks 26 (markedSeed 0)) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00065 :
    visit (shift 26 2 0) 1 [] (masks 26 (markedSeed 0)) 8 = true :=
  visit_of_node_check check00064 check00063

theorem check00066 :
    visit (shift 26 2 1) 1 [] (masks 26 (markedSeed 1)) 7 = true := by
  decide +kernel

theorem check00067 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 1 2 = true := by
  decide +kernel

theorem check00068 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 3 2 = true := by
  decide +kernel

theorem check00069 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 1 4 = true :=
  childrenOK_append check00067 check00068

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
