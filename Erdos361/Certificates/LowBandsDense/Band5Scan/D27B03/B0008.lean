module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0007
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00075 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 11 16 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00076 :
    childrenOK (shift 27 3 2) [] (masks 27 (markedSeed 2)) 6 1 26 = true :=
  childrenOK_append check00074 check00075

theorem check00077 :
    visit (shift 27 3 2) 1 [] (masks 27 (markedSeed 2)) 0 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00078 :
    visit (shift 27 3 2) 1 [] (masks 27 (markedSeed 2)) 7 = true :=
  visit_of_node_check check00077 check00076

theorem check00079 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 1 1 = true := by
  decide +kernel

theorem check00080 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 2 3 = true := by
  decide +kernel

theorem check00081 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 1 4 = true :=
  childrenOK_append check00079 check00080

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
