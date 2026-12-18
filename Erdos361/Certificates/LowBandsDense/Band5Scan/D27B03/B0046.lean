module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00413 :
    childrenOK (shift 27 3 24) [] (masks 27 (markedSeed 24)) 6 1 3 = true := by
  decide +kernel

theorem check00414 :
    childrenOK (shift 27 3 24) [] (masks 27 (markedSeed 24)) 6 4 3 = true := by
  decide +kernel

theorem check00415 :
    childrenOK (shift 27 3 24) [] (masks 27 (markedSeed 24)) 6 1 6 = true :=
  childrenOK_append check00413 check00414

theorem check00416 :
    childrenOK (shift 27 3 24) [] (masks 27 (markedSeed 24)) 6 7 20 = true := by
  decide +kernel

theorem check00417 :
    childrenOK (shift 27 3 24) [] (masks 27 (markedSeed 24)) 6 1 26 = true :=
  childrenOK_append check00415 check00416

theorem check00418 :
    visit (shift 27 3 24) 1 [] (masks 27 (markedSeed 24)) 0 = true := by
  decide +kernel

theorem check00419 :
    visit (shift 27 3 24) 1 [] (masks 27 (markedSeed 24)) 7 = true :=
  visit_of_node_check check00418 check00417

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
