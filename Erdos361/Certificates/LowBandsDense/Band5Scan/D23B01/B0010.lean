module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00097 :
    childrenOK (shift 23 1 20) [] (masks 23 (markedSeed 20)) 5 1 3 = true := by
  decide +kernel

theorem check00098 :
    childrenOK (shift 23 1 20) [] (masks 23 (markedSeed 20)) 5 4 19 = true := by
  decide +kernel

theorem check00099 :
    childrenOK (shift 23 1 20) [] (masks 23 (markedSeed 20)) 5 1 22 = true :=
  childrenOK_append check00097 check00098

theorem check00100 :
    visit (shift 23 1 20) 1 [] (masks 23 (markedSeed 20)) 0 = true := by
  decide +kernel

theorem check00101 :
    visit (shift 23 1 20) 1 [] (masks 23 (markedSeed 20)) 6 = true :=
  visit_of_node_check check00100 check00099

theorem check00102 :
    childrenOK (shift 23 1 21) [] (masks 23 (markedSeed 21)) 5 1 11 = true := by
  decide +kernel

theorem check00103 :
    childrenOK (shift 23 1 21) [] (masks 23 (markedSeed 21)) 5 12 11 = true := by
  decide +kernel

theorem check00104 :
    childrenOK (shift 23 1 21) [] (masks 23 (markedSeed 21)) 5 1 22 = true :=
  childrenOK_append check00102 check00103

theorem check00105 :
    visit (shift 23 1 21) 1 [] (masks 23 (markedSeed 21)) 0 = true := by
  decide +kernel

theorem check00106 :
    visit (shift 23 1 21) 1 [] (masks 23 (markedSeed 21)) 6 = true :=
  visit_of_node_check check00105 check00104

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
