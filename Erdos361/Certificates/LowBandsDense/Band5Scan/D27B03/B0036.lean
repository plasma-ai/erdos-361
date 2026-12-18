module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0035
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0002

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00324 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 8 2 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00325 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 9 = true :=
  childrenOK_append check00323 check00324

theorem check00326 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 10 17 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00327 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 26 = true :=
  childrenOK_append check00325 check00326

theorem check00328 :
    visit (shift 27 3 17) 1 [] (masks 27 (markedSeed 17)) 0 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00329 :
    visit (shift 27 3 17) 1 [] (masks 27 (markedSeed 17)) 7 = true :=
  visit_of_node_check check00328 check00327

theorem check00330 :
    childrenOK (shift 27 3 18) [] (masks 27 (markedSeed 18)) 6 1 3 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
