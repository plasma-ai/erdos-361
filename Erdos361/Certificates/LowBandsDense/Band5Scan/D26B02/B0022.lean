module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0021
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00181 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 5 1 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00182 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 5 = true :=
  childrenOK_append check00180 check00181

theorem check00183 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 6 2 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00184 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 7 = true :=
  childrenOK_append check00182 check00183

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
