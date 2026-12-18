module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0014

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00127 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 5 4 = true := by
  decide +kernel

theorem check00128 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 1 8 = true :=
  childrenOK_append check00126 check00127

theorem check00129 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 9 17 = true := by
  decide +kernel

theorem check00130 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 1 25 = true :=
  childrenOK_append check00128 check00129

theorem check00131 :
    visit (shift 26 2 8) 1 [] (masks 26 (markedSeed 8)) 0 = true := by
  decide +kernel

theorem check00132 :
    visit (shift 26 2 8) 1 [] (masks 26 (markedSeed 8)) 7 = true :=
  visit_of_node_check check00131 check00130

theorem check00133 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
