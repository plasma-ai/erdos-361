module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0021
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00196 :
    childrenOK (shift 27 3 9) [] (masks 27 (markedSeed 9)) 6 10 17 = true := by
  decide +kernel

theorem check00197 :
    childrenOK (shift 27 3 9) [] (masks 27 (markedSeed 9)) 6 1 26 = true :=
  childrenOK_append check00195 check00196

theorem check00198 :
    visit (shift 27 3 9) 1 [] (masks 27 (markedSeed 9)) 0 = true := by
  decide +kernel

theorem check00199 :
    visit (shift 27 3 9) 1 [] (masks 27 (markedSeed 9)) 7 = true :=
  visit_of_node_check check00198 check00197

theorem check00200 :
    visit (shift 27 3 10) 1 [] (masks 27 (markedSeed 10)) 7 = true := by
  decide +kernel

theorem check00201 :
    childrenOK (shift 27 3 11) [1] (adjoin 27 1 (masks 27 (markedSeed 11))) 5 2 25 = true := by
  rw [shift_eq_cached011]
  decide +kernel

theorem check00202 :
    visit (shift 27 3 11) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 11))) 0 = true := by
  rw [shift_eq_cached011]
  decide +kernel

theorem check00203 :
    visit (shift 27 3 11) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 11))) 6 = true :=
  visit_of_node_check check00202 check00201

theorem check00204 :
    childrenOK (shift 27 3 11) [] (masks 27 (markedSeed 11)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00203

theorem check00205 :
    childrenOK (shift 27 3 11) [2] (adjoin 27 2 (masks 27 (markedSeed 11))) 5 3 13 = true := by
  rw [shift_eq_cached011]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
