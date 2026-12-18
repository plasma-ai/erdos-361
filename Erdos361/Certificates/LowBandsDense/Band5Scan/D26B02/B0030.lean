module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00246 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 1 1 = true := by
  decide +kernel

theorem check00247 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 2 2 = true := by
  decide +kernel

theorem check00248 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 1 3 = true :=
  childrenOK_append check00246 check00247

theorem check00249 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 4 4 = true := by
  decide +kernel

theorem check00250 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 1 7 = true :=
  childrenOK_append check00248 check00249

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
