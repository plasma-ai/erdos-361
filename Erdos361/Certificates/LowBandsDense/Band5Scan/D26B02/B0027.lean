module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00223 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 1 1 = true := by
  decide +kernel

theorem check00224 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 2 1 = true := by
  decide +kernel

theorem check00225 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 1 2 = true :=
  childrenOK_append check00223 check00224

theorem check00226 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 3 3 = true := by
  decide +kernel

theorem check00227 :
    childrenOK (shift 26 2 19) [] (masks 26 (markedSeed 19)) 6 1 5 = true :=
  childrenOK_append check00225 check00226

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
