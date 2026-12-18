module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0008

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00072 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 7 4 = true := by
  decide +kernel

theorem check00073 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 1 10 = true :=
  childrenOK_append check00071 check00072

theorem check00074 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 11 14 = true := by
  decide +kernel

theorem check00075 :
    childrenOK (shift 25 5 5) [] (masks 25 (markedSeed 5)) 5 1 24 = true :=
  childrenOK_append check00073 check00074

theorem check00076 :
    visit (shift 25 5 5) 1 [] (masks 25 (markedSeed 5)) 0 = true := by
  decide +kernel

theorem check00077 :
    visit (shift 25 5 5) 1 [] (masks 25 (markedSeed 5)) 6 = true :=
  visit_of_node_check check00076 check00075

theorem check00078 :
    visit (shift 25 5 6) 1 [] (masks 25 (markedSeed 6)) 6 = true := by
  decide +kernel

theorem check00079 :
    childrenOK (shift 25 5 7) [] (masks 25 (markedSeed 7)) 5 1 3 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05
