module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 1 3 = true := by
  decide +kernel

theorem check00001 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 4 1 = true := by
  decide +kernel

theorem check00002 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 1 4 = true :=
  childrenOK_append check00000 check00001

theorem check00003 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 5 1 = true := by
  decide +kernel

theorem check00004 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 1 5 = true :=
  childrenOK_append check00002 check00003

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
