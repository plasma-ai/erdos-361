module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00035 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 7 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00036 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 7 = true :=
  childrenOK_append check00034 check00035

theorem check00037 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 8 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00038 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 10 = true :=
  childrenOK_append check00036 check00037

theorem check00039 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 11 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00040 :
    childrenOK (shift 25 5 0) [] (masks 25 (markedSeed 0)) 6 1 15 = true :=
  childrenOK_append check00038 check00039

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
