module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0012

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00108 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 10 7 = true := by
  decide +kernel

theorem check00109 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 1 16 = true :=
  childrenOK_append check00107 check00108

theorem check00110 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 17 9 = true := by
  decide +kernel

theorem check00111 :
    childrenOK (shift 26 2 5) [] (masks 26 (markedSeed 5)) 6 1 25 = true :=
  childrenOK_append check00109 check00110

theorem check00112 :
    visit (shift 26 2 5) 1 [] (masks 26 (markedSeed 5)) 0 = true := by
  decide +kernel

theorem check00113 :
    visit (shift 26 2 5) 1 [] (masks 26 (markedSeed 5)) 7 = true :=
  visit_of_node_check check00112 check00111

theorem check00114 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 1 1 = true := by
  decide +kernel

theorem check00115 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 2 5 = true := by
  decide +kernel

theorem check00116 :
    childrenOK (shift 26 2 6) [] (masks 26 (markedSeed 6)) 6 1 6 = true :=
  childrenOK_append check00114 check00115

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
