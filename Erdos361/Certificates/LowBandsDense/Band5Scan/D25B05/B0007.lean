module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00060 :
    childrenOK (shift 25 5 4) [] (masks 25 (markedSeed 4)) 5 1 2 = true := by
  decide +kernel

theorem check00061 :
    childrenOK (shift 25 5 4) [] (masks 25 (markedSeed 4)) 5 3 7 = true := by
  decide +kernel

theorem check00062 :
    childrenOK (shift 25 5 4) [] (masks 25 (markedSeed 4)) 5 1 9 = true :=
  childrenOK_append check00060 check00061

theorem check00063 :
    childrenOK (shift 25 5 4) [] (masks 25 (markedSeed 4)) 5 10 15 = true := by
  decide +kernel

theorem check00064 :
    childrenOK (shift 25 5 4) [] (masks 25 (markedSeed 4)) 5 1 24 = true :=
  childrenOK_append check00062 check00063

theorem check00065 :
    visit (shift 25 5 4) 1 [] (masks 25 (markedSeed 4)) 0 = true := by
  decide +kernel

theorem check00066 :
    visit (shift 25 5 4) 1 [] (masks 25 (markedSeed 4)) 6 = true :=
  visit_of_node_check check00065 check00064

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
