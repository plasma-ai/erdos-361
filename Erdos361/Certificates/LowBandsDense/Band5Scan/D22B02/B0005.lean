module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00031 :
    visit (shift 22 2 13) 1 [] (masks 22 (markedSeed 13)) 5 = true := by
  decide +kernel

theorem check00032 :
    visit (shift 22 2 14) 1 [] (masks 22 (markedSeed 14)) 5 = true := by
  decide +kernel

theorem check00033 :
    childrenOK (shift 22 2 15) [] (masks 22 (markedSeed 15)) 4 1 10 = true := by
  decide +kernel

theorem check00034 :
    childrenOK (shift 22 2 15) [] (masks 22 (markedSeed 15)) 4 11 11 = true := by
  decide +kernel

theorem check00035 :
    childrenOK (shift 22 2 15) [] (masks 22 (markedSeed 15)) 4 1 21 = true :=
  childrenOK_append check00033 check00034

theorem check00036 :
    visit (shift 22 2 15) 1 [] (masks 22 (markedSeed 15)) 0 = true := by
  decide +kernel

theorem check00037 :
    visit (shift 22 2 15) 1 [] (masks 22 (markedSeed 15)) 5 = true :=
  visit_of_node_check check00036 check00035

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
