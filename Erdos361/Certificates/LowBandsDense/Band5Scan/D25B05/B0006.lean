module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00053 :
    childrenOK (shift 25 5 3) [] (masks 25 (markedSeed 3)) 5 1 1 = true := by
  decide +kernel

theorem check00054 :
    childrenOK (shift 25 5 3) [] (masks 25 (markedSeed 3)) 5 2 5 = true := by
  decide +kernel

theorem check00055 :
    childrenOK (shift 25 5 3) [] (masks 25 (markedSeed 3)) 5 1 6 = true :=
  childrenOK_append check00053 check00054

theorem check00056 :
    childrenOK (shift 25 5 3) [] (masks 25 (markedSeed 3)) 5 7 18 = true := by
  decide +kernel

theorem check00057 :
    childrenOK (shift 25 5 3) [] (masks 25 (markedSeed 3)) 5 1 24 = true :=
  childrenOK_append check00055 check00056

theorem check00058 :
    visit (shift 25 5 3) 1 [] (masks 25 (markedSeed 3)) 0 = true := by
  decide +kernel

theorem check00059 :
    visit (shift 25 5 3) 1 [] (masks 25 (markedSeed 3)) 6 = true :=
  visit_of_node_check check00058 check00057

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
