module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00094 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 1 2 = true := by
  decide +kernel

theorem check00095 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 3 3 = true := by
  decide +kernel

theorem check00096 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 1 5 = true :=
  childrenOK_append check00094 check00095

theorem check00097 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 6 8 = true := by
  decide +kernel

theorem check00098 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 1 13 = true :=
  childrenOK_append check00096 check00097

theorem check00099 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 14 12 = true := by
  decide +kernel

theorem check00100 :
    childrenOK (shift 26 2 4) [] (masks 26 (markedSeed 4)) 6 1 25 = true :=
  childrenOK_append check00098 check00099

theorem check00101 :
    visit (shift 26 2 4) 1 [] (masks 26 (markedSeed 4)) 0 = true := by
  decide +kernel

theorem check00102 :
    visit (shift 26 2 4) 1 [] (masks 26 (markedSeed 4)) 7 = true :=
  visit_of_node_check check00101 check00100

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
