module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00268 :
    childrenOK (shift 26 2 24) [] (masks 26 (markedSeed 24)) 6 1 4 = true := by
  decide +kernel

theorem check00269 :
    childrenOK (shift 26 2 24) [] (masks 26 (markedSeed 24)) 6 5 4 = true := by
  decide +kernel

theorem check00270 :
    childrenOK (shift 26 2 24) [] (masks 26 (markedSeed 24)) 6 1 8 = true :=
  childrenOK_append check00268 check00269

theorem check00271 :
    childrenOK (shift 26 2 24) [] (masks 26 (markedSeed 24)) 6 9 17 = true := by
  decide +kernel

theorem check00272 :
    childrenOK (shift 26 2 24) [] (masks 26 (markedSeed 24)) 6 1 25 = true :=
  childrenOK_append check00270 check00271

theorem check00273 :
    visit (shift 26 2 24) 1 [] (masks 26 (markedSeed 24)) 0 = true := by
  decide +kernel

theorem check00274 :
    visit (shift 26 2 24) 1 [] (masks 26 (markedSeed 24)) 7 = true :=
  visit_of_node_check check00273 check00272

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
