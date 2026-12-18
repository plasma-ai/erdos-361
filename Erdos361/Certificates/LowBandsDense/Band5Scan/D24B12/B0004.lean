module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00032 :
    childrenOK (shift 24 12 2) [] (masks 24 (markedSeed 2)) 5 1 6 = true := by
  decide +kernel

theorem check00033 :
    childrenOK (shift 24 12 2) [] (masks 24 (markedSeed 2)) 5 7 17 = true := by
  decide +kernel

theorem check00034 :
    childrenOK (shift 24 12 2) [] (masks 24 (markedSeed 2)) 5 1 23 = true :=
  childrenOK_append check00032 check00033

theorem check00035 :
    visit (shift 24 12 2) 1 [] (masks 24 (markedSeed 2)) 0 = true := by
  decide +kernel

theorem check00036 :
    visit (shift 24 12 2) 1 [] (masks 24 (markedSeed 2)) 6 = true :=
  visit_of_node_check check00035 check00034

theorem check00037 :
    visit (shift 24 12 3) 1 [] (masks 24 (markedSeed 3)) 6 = true := by
  decide +kernel

theorem check00038 :
    visit (shift 24 12 4) 1 [] (masks 24 (markedSeed 4)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12
