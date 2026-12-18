module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0011
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00107 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 8 4 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00108 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 11 = true :=
  childrenOK_append check00106 check00107

theorem check00109 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 12 15 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00110 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 26 = true :=
  childrenOK_append check00108 check00109

theorem check00111 :
    visit (shift 27 3 4) 1 [] (masks 27 (markedSeed 4)) 0 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00112 :
    visit (shift 27 3 4) 1 [] (masks 27 (markedSeed 4)) 7 = true :=
  visit_of_node_check check00111 check00110

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
