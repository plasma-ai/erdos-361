module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0008

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00082 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 5 4 = true := by
  decide +kernel

theorem check00083 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 1 8 = true :=
  childrenOK_append check00081 check00082

theorem check00084 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 9 18 = true := by
  decide +kernel

theorem check00085 :
    childrenOK (shift 27 3 3) [] (masks 27 (markedSeed 3)) 6 1 26 = true :=
  childrenOK_append check00083 check00084

theorem check00086 :
    visit (shift 27 3 3) 1 [] (masks 27 (markedSeed 3)) 0 = true := by
  decide +kernel

theorem check00087 :
    visit (shift 27 3 3) 1 [] (masks 27 (markedSeed 3)) 7 = true :=
  visit_of_node_check check00086 check00085

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
