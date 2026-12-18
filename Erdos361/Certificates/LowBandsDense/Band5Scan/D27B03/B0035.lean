module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0034
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0002

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00313 :
    childrenOK (shift 27 3 17) [4] (adjoin 27 4 (masks 27 (markedSeed 17))) 5 5 8 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00314 :
    childrenOK (shift 27 3 17) [4] (adjoin 27 4 (masks 27 (markedSeed 17))) 5 13 14 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00315 :
    childrenOK (shift 27 3 17) [4] (adjoin 27 4 (masks 27 (markedSeed 17))) 5 5 22 = true :=
  childrenOK_append check00313 check00314

theorem check00316 :
    visit (shift 27 3 17) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 17))) 0 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00317 :
    visit (shift 27 3 17) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 17))) 6 = true :=
  visit_of_node_check check00316 check00315

theorem check00318 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 4 1 = true :=
  childrenOK_singleton_of_child check00317

theorem check00319 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 4 = true :=
  childrenOK_append check00312 check00318

theorem check00320 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 5 2 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00321 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 6 = true :=
  childrenOK_append check00319 check00320

theorem check00322 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 7 1 = true := by
  rw [shift_eq_cached017]
  decide +kernel

theorem check00323 :
    childrenOK (shift 27 3 17) [] (masks 27 (markedSeed 17)) 6 1 7 = true :=
  childrenOK_append check00321 check00322

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
