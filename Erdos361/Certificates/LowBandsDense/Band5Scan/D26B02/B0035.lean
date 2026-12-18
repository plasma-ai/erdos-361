module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0034

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00283 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 7 4 = true := by
  decide +kernel

theorem check00284 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 1 10 = true :=
  childrenOK_append check00282 check00283

theorem check00285 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 11 15 = true := by
  decide +kernel

theorem check00286 :
    childrenOK (shift 26 2 25) [] (masks 26 (markedSeed 25)) 6 1 25 = true :=
  childrenOK_append check00284 check00285

theorem check00287 :
    visit (shift 26 2 25) 1 [] (masks 26 (markedSeed 25)) 0 = true := by
  decide +kernel

theorem check00288 :
    visit (shift 26 2 25) 1 [] (masks 26 (markedSeed 25)) 7 = true :=
  visit_of_node_check check00287 check00286

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
