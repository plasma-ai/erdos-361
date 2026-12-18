module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0028

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00238 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 3 2 = true := by
  decide +kernel

theorem check00239 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 1 4 = true :=
  childrenOK_append check00237 check00238

theorem check00240 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 5 3 = true := by
  decide +kernel

theorem check00241 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 1 7 = true :=
  childrenOK_append check00239 check00240

theorem check00242 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 8 18 = true := by
  decide +kernel

theorem check00243 :
    childrenOK (shift 26 2 21) [] (masks 26 (markedSeed 21)) 6 1 25 = true :=
  childrenOK_append check00241 check00242

theorem check00244 :
    visit (shift 26 2 21) 1 [] (masks 26 (markedSeed 21)) 0 = true := by
  decide +kernel

theorem check00245 :
    visit (shift 26 2 21) 1 [] (masks 26 (markedSeed 21)) 7 = true :=
  visit_of_node_check check00244 check00243

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
