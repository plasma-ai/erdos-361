module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0027

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00228 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 6 5 = true := by
  decide +kernel

theorem check00229 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 1 10 = true :=
  childrenOK_append check00227 check00228

theorem check00230 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 11 15 = true := by
  decide +kernel

theorem check00231 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 1 25 = true :=
  childrenOK_append check00229 check00230

theorem check00232 :
    visit (shift 26 2 19) 1 [] (masks 26 (markedSeed 19)) 0 = true := by
  decide +kernel

theorem check00233 :
    visit (shift 26 2 19) 1 [] (masks 26 (markedSeed 19)) 7 = true :=
  visit_of_node_check check00232 check00231

theorem check00234 :
    visit (shift 26 2 20) 1 [] (masks 26 (markedSeed 20)) 7 = true := by
  decide +kernel

theorem check00235 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 1 1 = true := by
  decide +kernel

theorem check00236 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 2 1 = true := by
  decide +kernel

theorem check00237 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 1 2 = true :=
  childrenOK_append check00235 check00236

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
