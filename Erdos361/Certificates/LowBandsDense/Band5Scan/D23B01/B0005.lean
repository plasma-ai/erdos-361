module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00044 :
    childrenOK (shift 23 1 7) [] (masks 23 (markedSeed 7)) 5 1 14 = true := by
  decide +kernel

theorem check00045 :
    childrenOK (shift 23 1 7) [] (masks 23 (markedSeed 7)) 5 15 8 = true := by
  decide +kernel

theorem check00046 :
    childrenOK (shift 23 1 7) [] (masks 23 (markedSeed 7)) 5 1 22 = true :=
  childrenOK_append check00044 check00045

theorem check00047 :
    visit (shift 23 1 7) 1 [] (masks 23 (markedSeed 7)) 0 = true := by
  decide +kernel

theorem check00048 :
    visit (shift 23 1 7) 1 [] (masks 23 (markedSeed 7)) 6 = true :=
  visit_of_node_check check00047 check00046

theorem check00049 :
    visit (shift 23 1 8) 1 [] (masks 23 (markedSeed 8)) 6 = true := by
  decide +kernel

theorem check00050 :
    childrenOK (shift 23 1 9) [] (masks 23 (markedSeed 9)) 5 1 14 = true := by
  decide +kernel

theorem check00051 :
    childrenOK (shift 23 1 9) [] (masks 23 (markedSeed 9)) 5 15 8 = true := by
  decide +kernel

theorem check00052 :
    childrenOK (shift 23 1 9) [] (masks 23 (markedSeed 9)) 5 1 22 = true :=
  childrenOK_append check00050 check00051

theorem check00053 :
    visit (shift 23 1 9) 1 [] (masks 23 (markedSeed 9)) 0 = true := by
  decide +kernel

theorem check00054 :
    visit (shift 23 1 9) 1 [] (masks 23 (markedSeed 9)) 6 = true :=
  visit_of_node_check check00053 check00052

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
