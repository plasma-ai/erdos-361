module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0016

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00140 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 8 6 = true := by
  decide +kernel

theorem check00141 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 13 = true :=
  childrenOK_append check00139 check00140

theorem check00142 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 14 12 = true := by
  decide +kernel

theorem check00143 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 25 = true :=
  childrenOK_append check00141 check00142

theorem check00144 :
    visit (shift 26 2 9) 1 [] (masks 26 (markedSeed 9)) 0 = true := by
  decide +kernel

theorem check00145 :
    visit (shift 26 2 9) 1 [] (masks 26 (markedSeed 9)) 7 = true :=
  visit_of_node_check check00144 check00143

theorem check00146 :
    childrenOK (shift 26 2 10) [] (masks 26 (markedSeed 10)) 6 1 2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
