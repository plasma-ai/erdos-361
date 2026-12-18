module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0013

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00117 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 7 10 = true := by
  decide +kernel

theorem check00118 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 1 16 = true :=
  childrenOK_append check00116 check00117

theorem check00119 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 17 9 = true := by
  decide +kernel

theorem check00120 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 1 25 = true :=
  childrenOK_append check00118 check00119

theorem check00121 :
    visit (shift 26 2 6) 1 [] (masks 26 (markedSeed 6)) 0 = true := by
  decide +kernel

theorem check00122 :
    visit (shift 26 2 6) 1 [] (masks 26 (markedSeed 6)) 7 = true :=
  visit_of_node_check check00121 check00120

theorem check00123 :
    visit (shift 26 2 7) 1 [] (masks 26 (markedSeed 7)) 7 = true := by
  decide +kernel

theorem check00124 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 1 2 = true := by
  decide +kernel

theorem check00125 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 3 2 = true := by
  decide +kernel

theorem check00126 :
    childrenOK (shift 26 2 8) [] (masks 26 (markedSeed 8)) 6 1 4 = true :=
  childrenOK_append check00124 check00125

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
