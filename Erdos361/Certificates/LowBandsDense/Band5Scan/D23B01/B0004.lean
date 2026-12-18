module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00033 :
    childrenOK (shift 23 1 4) [] (masks 23 (markedSeed 4)) 5 1 6 = true := by
  decide +kernel

theorem check00034 :
    childrenOK (shift 23 1 4) [] (masks 23 (markedSeed 4)) 5 7 16 = true := by
  decide +kernel

theorem check00035 :
    childrenOK (shift 23 1 4) [] (masks 23 (markedSeed 4)) 5 1 22 = true :=
  childrenOK_append check00033 check00034

theorem check00036 :
    visit (shift 23 1 4) 1 [] (masks 23 (markedSeed 4)) 0 = true := by
  decide +kernel

theorem check00037 :
    visit (shift 23 1 4) 1 [] (masks 23 (markedSeed 4)) 6 = true :=
  visit_of_node_check check00036 check00035

theorem check00038 :
    childrenOK (shift 23 1 5) [] (masks 23 (markedSeed 5)) 5 1 12 = true := by
  decide +kernel

theorem check00039 :
    childrenOK (shift 23 1 5) [] (masks 23 (markedSeed 5)) 5 13 10 = true := by
  decide +kernel

theorem check00040 :
    childrenOK (shift 23 1 5) [] (masks 23 (markedSeed 5)) 5 1 22 = true :=
  childrenOK_append check00038 check00039

theorem check00041 :
    visit (shift 23 1 5) 1 [] (masks 23 (markedSeed 5)) 0 = true := by
  decide +kernel

theorem check00042 :
    visit (shift 23 1 5) 1 [] (masks 23 (markedSeed 5)) 6 = true :=
  visit_of_node_check check00041 check00040

theorem check00043 :
    visit (shift 23 1 6) 1 [] (masks 23 (markedSeed 6)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
