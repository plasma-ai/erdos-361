module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0025

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00214 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 5 2 = true := by
  decide +kernel

theorem check00215 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 6 = true :=
  childrenOK_append check00213 check00214

theorem check00216 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 7 12 = true := by
  decide +kernel

theorem check00217 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 18 = true :=
  childrenOK_append check00215 check00216

theorem check00218 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 19 7 = true := by
  decide +kernel

theorem check00219 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 25 = true :=
  childrenOK_append check00217 check00218

theorem check00220 :
    visit (shift 26 2 17) 1 [] (masks 26 (markedSeed 17)) 0 = true := by
  decide +kernel

theorem check00221 :
    visit (shift 26 2 17) 1 [] (masks 26 (markedSeed 17)) 7 = true :=
  visit_of_node_check check00220 check00219

theorem check00222 :
    visit (shift 26 2 18) 1 [] (masks 26 (markedSeed 18)) 7 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
