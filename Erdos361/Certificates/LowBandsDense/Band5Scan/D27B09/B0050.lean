module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00449 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 1 1 = true := by
  decide +kernel

theorem check00450 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 2 2 = true := by
  decide +kernel

theorem check00451 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 1 3 = true :=
  childrenOK_append check00449 check00450

theorem check00452 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 4 4 = true := by
  decide +kernel

theorem check00453 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 1 7 = true :=
  childrenOK_append check00451 check00452

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
