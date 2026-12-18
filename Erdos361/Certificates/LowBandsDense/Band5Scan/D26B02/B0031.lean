module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0030

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00251 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 8 16 = true := by
  decide +kernel

theorem check00252 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 1 23 = true :=
  childrenOK_append check00250 check00251

theorem check00253 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 24 2 = true := by
  decide +kernel

theorem check00254 :
    childrenOK (shift 26 2 22) [] (masks 26 (markedSeed 22)) 6 1 25 = true :=
  childrenOK_append check00252 check00253

theorem check00255 :
    visit (shift 26 2 22) 1 [] (masks 26 (markedSeed 22)) 0 = true := by
  decide +kernel

theorem check00256 :
    visit (shift 26 2 22) 1 [] (masks 26 (markedSeed 22)) 7 = true :=
  visit_of_node_check check00255 check00254

theorem check00257 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 1 1 = true := by
  decide +kernel

theorem check00258 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 2 1 = true := by
  decide +kernel

theorem check00259 :
    childrenOK (shift 26 2 23) [] (masks 26 (markedSeed 23)) 6 1 2 = true :=
  childrenOK_append check00257 check00258

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
