module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0036
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0002

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00331 :
    childrenOK (shift 27 3 18) [] (masks 27 (markedSeed 18)) 6 4 2 = true := by
  decide +kernel

theorem check00332 :
    childrenOK (shift 27 3 18) [] (masks 27 (markedSeed 18)) 6 1 5 = true :=
  childrenOK_append check00330 check00331

theorem check00333 :
    childrenOK (shift 27 3 18) [] (masks 27 (markedSeed 18)) 6 6 21 = true := by
  decide +kernel

theorem check00334 :
    childrenOK (shift 27 3 18) [] (masks 27 (markedSeed 18)) 6 1 26 = true :=
  childrenOK_append check00332 check00333

theorem check00335 :
    visit (shift 27 3 18) 1 [] (masks 27 (markedSeed 18)) 0 = true := by
  decide +kernel

theorem check00336 :
    visit (shift 27 3 18) 1 [] (masks 27 (markedSeed 18)) 7 = true :=
  visit_of_node_check check00335 check00334

theorem check00337 :
    visit (shift 27 3 19) 1 [] (masks 27 (markedSeed 19)) 7 = true := by
  decide +kernel

theorem check00338 :
    childrenOK (shift 27 3 20) [] (masks 27 (markedSeed 20)) 6 1 1 = true := by
  rw [shift_eq_cached020]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
