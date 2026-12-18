module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00025 :
    childrenOK (shift 24 12 1) [] (masks 24 (markedSeed 1)) 5 1 3 = true := by
  decide +kernel

theorem check00026 :
    childrenOK (shift 24 12 1) [] (masks 24 (markedSeed 1)) 5 4 7 = true := by
  decide +kernel

theorem check00027 :
    childrenOK (shift 24 12 1) [] (masks 24 (markedSeed 1)) 5 1 10 = true :=
  childrenOK_append check00025 check00026

theorem check00028 :
    childrenOK (shift 24 12 1) [] (masks 24 (markedSeed 1)) 5 11 13 = true := by
  decide +kernel

theorem check00029 :
    childrenOK (shift 24 12 1) [] (masks 24 (markedSeed 1)) 5 1 23 = true :=
  childrenOK_append check00027 check00028

theorem check00030 :
    visit (shift 24 12 1) 1 [] (masks 24 (markedSeed 1)) 0 = true := by
  decide +kernel

theorem check00031 :
    visit (shift 24 12 1) 1 [] (masks 24 (markedSeed 1)) 6 = true :=
  visit_of_node_check check00030 check00029

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
