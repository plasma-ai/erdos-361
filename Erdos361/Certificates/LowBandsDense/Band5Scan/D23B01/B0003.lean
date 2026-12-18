module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00027 :
    childrenOK (shift 23 1 2) [] (masks 23 (markedSeed 2)) 5 1 11 = true := by
  decide +kernel

theorem check00028 :
    childrenOK (shift 23 1 2) [] (masks 23 (markedSeed 2)) 5 12 11 = true := by
  decide +kernel

theorem check00029 :
    childrenOK (shift 23 1 2) [] (masks 23 (markedSeed 2)) 5 1 22 = true :=
  childrenOK_append check00027 check00028

theorem check00030 :
    visit (shift 23 1 2) 1 [] (masks 23 (markedSeed 2)) 0 = true := by
  decide +kernel

theorem check00031 :
    visit (shift 23 1 2) 1 [] (masks 23 (markedSeed 2)) 6 = true :=
  visit_of_node_check check00030 check00029

theorem check00032 :
    visit (shift 23 1 3) 1 [] (masks 23 (markedSeed 3)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
