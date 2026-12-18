module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0007

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00070 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 5 4 = true := by
  decide +kernel

theorem check00071 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 1 8 = true :=
  childrenOK_append check00069 check00070

theorem check00072 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 9 17 = true := by
  decide +kernel

theorem check00073 :
    childrenOK (shift 26 2 2) [] (masks 26 (markedSeed 2)) 6 1 25 = true :=
  childrenOK_append check00071 check00072

theorem check00074 :
    visit (shift 26 2 2) 1 [] (masks 26 (markedSeed 2)) 0 = true := by
  decide +kernel

theorem check00075 :
    visit (shift 26 2 2) 1 [] (masks 26 (markedSeed 2)) 7 = true :=
  visit_of_node_check check00074 check00073

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
