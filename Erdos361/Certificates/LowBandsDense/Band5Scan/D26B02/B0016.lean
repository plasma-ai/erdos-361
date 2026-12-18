module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0015

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00134 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 3 1 = true := by
  decide +kernel

theorem check00135 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 3 = true :=
  childrenOK_append check00133 check00134

theorem check00136 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 4 2 = true := by
  decide +kernel

theorem check00137 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 5 = true :=
  childrenOK_append check00135 check00136

theorem check00138 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 6 2 = true := by
  decide +kernel

theorem check00139 :
    childrenOK (shift 26 2 9) [] (masks 26 (markedSeed 9)) 6 1 7 = true :=
  childrenOK_append check00137 check00138

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
