module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0031

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00260 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 3 2 = true := by
  decide +kernel

theorem check00261 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 1 4 = true :=
  childrenOK_append check00259 check00260

theorem check00262 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 5 2 = true := by
  decide +kernel

theorem check00263 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 1 6 = true :=
  childrenOK_append check00261 check00262

theorem check00264 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 7 19 = true := by
  decide +kernel

theorem check00265 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 1 25 = true :=
  childrenOK_append check00263 check00264

theorem check00266 :
    visit (shift 26 2 23) 1 [] (masks 26 (markedSeed 23)) 0 = true := by
  decide +kernel

theorem check00267 :
    visit (shift 26 2 23) 1 [] (masks 26 (markedSeed 23)) 7 = true :=
  visit_of_node_check check00266 check00265

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
