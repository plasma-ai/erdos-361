module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0017

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00147 :
    childrenOK (shift 26 2 10) [] (masks 26 (markedSeed 10)) 6 3 3 = true := by
  decide +kernel

theorem check00148 :
    childrenOK (shift 26 2 10) [] (masks 26 (markedSeed 10)) 6 1 5 = true :=
  childrenOK_append check00146 check00147

theorem check00149 :
    childrenOK (shift 26 2 10) [] (masks 26 (markedSeed 10)) 6 6 20 = true := by
  decide +kernel

theorem check00150 :
    childrenOK (shift 26 2 10) [] (masks 26 (markedSeed 10)) 6 1 25 = true :=
  childrenOK_append check00148 check00149

theorem check00151 :
    visit (shift 26 2 10) 1 [] (masks 26 (markedSeed 10)) 0 = true := by
  decide +kernel

theorem check00152 :
    visit (shift 26 2 10) 1 [] (masks 26 (markedSeed 10)) 7 = true :=
  visit_of_node_check check00151 check00150

theorem check00153 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 1 3 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
