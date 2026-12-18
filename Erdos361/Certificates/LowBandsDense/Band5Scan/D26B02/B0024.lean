module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0023
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00198 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 2 1 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00199 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 1 2 = true :=
  childrenOK_append check00197 check00198

theorem check00200 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 3 2 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00201 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 1 4 = true :=
  childrenOK_append check00199 check00200

theorem check00202 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 5 5 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00203 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 1 9 = true :=
  childrenOK_append check00201 check00202

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
