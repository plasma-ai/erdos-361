module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0050
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.Caps0004

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00454 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 8 19 = true := by
  decide +kernel

theorem check00455 :
    childrenOK (shift 27 9 24) [] (masks 27 (markedSeed 24)) 6 1 26 = true :=
  childrenOK_append check00453 check00454

theorem check00456 :
    visit (shift 27 9 24) 1 [] (masks 27 (markedSeed 24)) 0 = true := by
  decide +kernel

theorem check00457 :
    visit (shift 27 9 24) 1 [] (masks 27 (markedSeed 24)) 7 = true :=
  visit_of_node_check check00456 check00455

theorem check00458 :
    childrenOK (shift 27 9 25) [1] (adjoin 27 1 (masks 27 (markedSeed 25))) 5 2 8 = true := by
  rw [shift_eq_cached025]
  decide +kernel

theorem check00459 :
    childrenOK (shift 27 9 25) [1] (adjoin 27 1 (masks 27 (markedSeed 25))) 5 10 17 = true := by
  rw [shift_eq_cached025]
  decide +kernel

theorem check00460 :
    childrenOK (shift 27 9 25) [1] (adjoin 27 1 (masks 27 (markedSeed 25))) 5 2 25 = true :=
  childrenOK_append check00458 check00459

theorem check00461 :
    visit (shift 27 9 25) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 25))) 0 = true := by
  rw [shift_eq_cached025]
  decide +kernel

theorem check00462 :
    visit (shift 27 9 25) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 25))) 6 = true :=
  visit_of_node_check check00461 check00460

theorem check00463 :
    childrenOK (shift 27 9 25) [] (masks 27 (markedSeed 25)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00462

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09
