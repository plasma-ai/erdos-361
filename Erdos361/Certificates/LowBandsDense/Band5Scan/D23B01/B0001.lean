module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00012 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 5 1 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00013 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 5 = true :=
  childrenOK_append check00011 check00012

theorem check00014 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 6 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00015 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 8 = true :=
  childrenOK_append check00013 check00014

theorem check00016 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 9 5 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00017 :
    childrenOK (shift 23 1 0) [] (masks 23 (markedSeed 0)) 6 1 13 = true :=
  childrenOK_append check00015 check00016

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
