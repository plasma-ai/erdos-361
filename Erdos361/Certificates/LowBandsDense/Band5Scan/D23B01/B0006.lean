module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00055 :
    childrenOK (shift 23 1 10) [] (masks 23 (markedSeed 10)) 5 1 13 = true := by
  decide +kernel

theorem check00056 :
    childrenOK (shift 23 1 10) [] (masks 23 (markedSeed 10)) 5 14 9 = true := by
  decide +kernel

theorem check00057 :
    childrenOK (shift 23 1 10) [] (masks 23 (markedSeed 10)) 5 1 22 = true :=
  childrenOK_append check00055 check00056

theorem check00058 :
    visit (shift 23 1 10) 1 [] (masks 23 (markedSeed 10)) 0 = true := by
  decide +kernel

theorem check00059 :
    visit (shift 23 1 10) 1 [] (masks 23 (markedSeed 10)) 6 = true :=
  visit_of_node_check check00058 check00057

theorem check00060 :
    childrenOK (shift 23 1 11) [] (masks 23 (markedSeed 11)) 5 1 12 = true := by
  decide +kernel

theorem check00061 :
    childrenOK (shift 23 1 11) [] (masks 23 (markedSeed 11)) 5 13 10 = true := by
  decide +kernel

theorem check00062 :
    childrenOK (shift 23 1 11) [] (masks 23 (markedSeed 11)) 5 1 22 = true :=
  childrenOK_append check00060 check00061

theorem check00063 :
    visit (shift 23 1 11) 1 [] (masks 23 (markedSeed 11)) 0 = true := by
  decide +kernel

theorem check00064 :
    visit (shift 23 1 11) 1 [] (masks 23 (markedSeed 11)) 6 = true :=
  visit_of_node_check check00063 check00062

theorem check00065 :
    visit (shift 23 1 12) 1 [] (masks 23 (markedSeed 12)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
