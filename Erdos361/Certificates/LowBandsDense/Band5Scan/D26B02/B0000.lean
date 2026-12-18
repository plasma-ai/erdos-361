module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00001 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00002 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 5 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00003 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 2 = true :=
  childrenOK_append check00001 check00002

theorem check00004 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 6 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00005 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 3 = true :=
  childrenOK_append check00003 check00004

theorem check00006 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 7 2 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00007 :
    childrenOK (shift 26 2 0) [3] (adjoin 26 3 (masks 26 (markedSeed 0))) 6 4 5 = true :=
  childrenOK_append check00005 check00006

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
