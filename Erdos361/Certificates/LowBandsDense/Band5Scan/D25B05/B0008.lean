module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00067 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 1 1 = true := by
  decide +kernel

theorem check00068 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 2 2 = true := by
  decide +kernel

theorem check00069 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 1 3 = true :=
  childrenOK_append check00067 check00068

theorem check00070 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 4 3 = true := by
  decide +kernel

theorem check00071 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 1 6 = true :=
  childrenOK_append check00069 check00070

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
