module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00077 :
    childrenOK (shift 23 1 16) [] (masks 23 (markedSeed 16)) 5 1 8 = true := by
  decide +kernel

theorem check00078 :
    childrenOK (shift 23 1 16) [] (masks 23 (markedSeed 16)) 5 9 14 = true := by
  decide +kernel

theorem check00079 :
    childrenOK (shift 23 1 16) [] (masks 23 (markedSeed 16)) 5 1 22 = true :=
  childrenOK_append check00077 check00078

theorem check00080 :
    visit (shift 23 1 16) 1 [] (masks 23 (markedSeed 16)) 0 = true := by
  decide +kernel

theorem check00081 :
    visit (shift 23 1 16) 1 [] (masks 23 (markedSeed 16)) 6 = true :=
  visit_of_node_check check00080 check00079

theorem check00082 :
    childrenOK (shift 23 1 17) [] (masks 23 (markedSeed 17)) 5 1 8 = true := by
  decide +kernel

theorem check00083 :
    childrenOK (shift 23 1 17) [] (masks 23 (markedSeed 17)) 5 9 14 = true := by
  decide +kernel

theorem check00084 :
    childrenOK (shift 23 1 17) [] (masks 23 (markedSeed 17)) 5 1 22 = true :=
  childrenOK_append check00082 check00083

theorem check00085 :
    visit (shift 23 1 17) 1 [] (masks 23 (markedSeed 17)) 0 = true := by
  decide +kernel

theorem check00086 :
    visit (shift 23 1 17) 1 [] (masks 23 (markedSeed 17)) 6 = true :=
  visit_of_node_check check00085 check00084

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
