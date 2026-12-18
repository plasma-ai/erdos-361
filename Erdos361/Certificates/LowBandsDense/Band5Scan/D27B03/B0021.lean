module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0020
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00189 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 16 11 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00190 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 26 = true :=
  childrenOK_append check00188 check00189

theorem check00191 :
    visit (shift 27 3 8) 1 [] (masks 27 (markedSeed 8)) 0 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00192 :
    visit (shift 27 3 8) 1 [] (masks 27 (markedSeed 8)) 7 = true :=
  visit_of_node_check check00191 check00190

theorem check00193 :
    childrenOK (shift 27 3 9) [] (masks 27 (markedSeed 9)) 6 1 4 = true := by
  decide +kernel

theorem check00194 :
    childrenOK (shift 27 3 9) [] (masks 27 (markedSeed 9)) 6 5 5 = true := by
  decide +kernel

theorem check00195 :
    childrenOK (shift 27 3 9) [] (masks 27 (markedSeed 9)) 6 1 9 = true :=
  childrenOK_append check00193 check00194

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
