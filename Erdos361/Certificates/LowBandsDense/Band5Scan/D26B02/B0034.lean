module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00275 :
    childrenOK (shift 26 2 25) [1] (adjoin 26 1 (masks 26 (markedSeed 25))) 5 2 15 = true := by
  decide +kernel

theorem check00276 :
    childrenOK (shift 26 2 25) [1] (adjoin 26 1 (masks 26 (markedSeed 25))) 5 17 9 = true := by
  decide +kernel

theorem check00277 :
    childrenOK (shift 26 2 25) [1] (adjoin 26 1 (masks 26 (markedSeed 25))) 5 2 24 = true :=
  childrenOK_append check00275 check00276

theorem check00278 :
    visit (shift 26 2 25) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 25))) 0 = true := by
  decide +kernel

theorem check00279 :
    visit (shift 26 2 25) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 25))) 6 = true :=
  visit_of_node_check check00278 check00277

theorem check00280 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00279

theorem check00281 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 2 5 = true := by
  decide +kernel

theorem check00282 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 1 6 = true :=
  childrenOK_append check00280 check00281

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
