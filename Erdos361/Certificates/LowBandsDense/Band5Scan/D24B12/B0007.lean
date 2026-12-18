module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00054 :
    childrenOK (shift 24 12 8) [] (masks 24 (markedSeed 8)) 5 1 2 = true := by
  decide +kernel

theorem check00055 :
    childrenOK (shift 24 12 8) [] (masks 24 (markedSeed 8)) 5 3 8 = true := by
  decide +kernel

theorem check00056 :
    childrenOK (shift 24 12 8) [] (masks 24 (markedSeed 8)) 5 1 10 = true :=
  childrenOK_append check00054 check00055

theorem check00057 :
    childrenOK (shift 24 12 8) [] (masks 24 (markedSeed 8)) 5 11 13 = true := by
  decide +kernel

theorem check00058 :
    childrenOK (shift 24 12 8) [] (masks 24 (markedSeed 8)) 5 1 23 = true :=
  childrenOK_append check00056 check00057

theorem check00059 :
    visit (shift 24 12 8) 1 [] (masks 24 (markedSeed 8)) 0 = true := by
  decide +kernel

theorem check00060 :
    visit (shift 24 12 8) 1 [] (masks 24 (markedSeed 8)) 6 = true :=
  visit_of_node_check check00059 check00058

theorem check00061 :
    visit (shift 24 12 9) 1 [] (masks 24 (markedSeed 9)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
