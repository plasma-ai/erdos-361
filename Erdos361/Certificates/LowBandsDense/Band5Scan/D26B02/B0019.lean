module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0018

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00154 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 4 1 = true := by
  decide +kernel

theorem check00155 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 1 4 = true :=
  childrenOK_append check00153 check00154

theorem check00156 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 5 2 = true := by
  decide +kernel

theorem check00157 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 1 6 = true :=
  childrenOK_append check00155 check00156

theorem check00158 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 7 5 = true := by
  decide +kernel

theorem check00159 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 1 11 = true :=
  childrenOK_append check00157 check00158

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
