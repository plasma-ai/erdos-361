module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0009
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00099 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 11 3 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00100 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 13 = true :=
  childrenOK_append check00098 check00099

theorem check00101 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 14 13 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00102 :
    childrenOK (shift 27 9 2) [] (masks 27 (markedSeed 2)) 6 1 26 = true :=
  childrenOK_append check00100 check00101

theorem check00103 :
    visit (shift 27 9 2) 1 [] (masks 27 (markedSeed 2)) 0 = true := by
  rw [shift_eq_cached002]
  decide +kernel

theorem check00104 :
    visit (shift 27 9 2) 1 [] (masks 27 (markedSeed 2)) 7 = true :=
  visit_of_node_check check00103 check00102

theorem check00105 :
    visit (shift 27 9 3) 1 [] (masks 27 (markedSeed 3)) 7 = true := by
  decide +kernel

theorem check00106 :
    childrenOK (shift 27 9 4) [] (masks 27 (markedSeed 4)) 6 1 1 = true := by
  rw [shift_eq_cached004]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
