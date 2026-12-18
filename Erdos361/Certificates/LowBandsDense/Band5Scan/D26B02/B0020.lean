module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0019

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00160 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 12 14 = true := by
  decide +kernel

theorem check00161 :
    childrenOK (shift 26 2 11) [] (masks 26 (markedSeed 11)) 6 1 25 = true :=
  childrenOK_append check00159 check00160

theorem check00162 :
    visit (shift 26 2 11) 1 [] (masks 26 (markedSeed 11)) 0 = true := by
  decide +kernel

theorem check00163 :
    visit (shift 26 2 11) 1 [] (masks 26 (markedSeed 11)) 7 = true :=
  visit_of_node_check check00162 check00161

theorem check00164 :
    childrenOK (shift 26 2 12) [] (masks 26 (markedSeed 12)) 6 1 2 = true := by
  decide +kernel

theorem check00165 :
    childrenOK (shift 26 2 12) [] (masks 26 (markedSeed 12)) 6 3 4 = true := by
  decide +kernel

theorem check00166 :
    childrenOK (shift 26 2 12) [] (masks 26 (markedSeed 12)) 6 1 6 = true :=
  childrenOK_append check00164 check00165

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
