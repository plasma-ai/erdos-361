module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00103 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 1 1 = true := by
  decide +kernel

theorem check00104 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 2 2 = true := by
  decide +kernel

theorem check00105 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 1 3 = true :=
  childrenOK_append check00103 check00104

theorem check00106 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 4 6 = true := by
  decide +kernel

theorem check00107 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 1 9 = true :=
  childrenOK_append check00105 check00106

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
