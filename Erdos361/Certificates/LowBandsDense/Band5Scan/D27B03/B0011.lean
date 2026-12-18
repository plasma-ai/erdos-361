module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0010
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00101 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 3 2 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00102 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 4 = true :=
  childrenOK_append check00100 check00101

theorem check00103 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 5 1 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00104 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 5 = true :=
  childrenOK_append check00102 check00103

theorem check00105 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 6 2 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00106 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 7 = true :=
  childrenOK_append check00104 check00105

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
