module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 27 3 0) [] (masks 27 (markedSeed 0)) 7 1 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 5 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00003 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 4 = true :=
  childrenOK_append check00001 check00002

theorem check00004 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 7 4 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00005 :
    childrenOK (shift 27 3 0) [2] (adjoin 27 2 (masks 27 (markedSeed 0))) 6 3 8 = true :=
  childrenOK_append check00003 check00004

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
