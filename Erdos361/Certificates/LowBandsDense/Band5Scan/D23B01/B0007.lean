module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00066 :
    childrenOK (shift 23 1 13) [] (masks 23 (markedSeed 13)) 5 1 11 = true := by
  decide +kernel

theorem check00067 :
    childrenOK (shift 23 1 13) [] (masks 23 (markedSeed 13)) 5 12 11 = true := by
  decide +kernel

theorem check00068 :
    childrenOK (shift 23 1 13) [] (masks 23 (markedSeed 13)) 5 1 22 = true :=
  childrenOK_append check00066 check00067

theorem check00069 :
    visit (shift 23 1 13) 1 [] (masks 23 (markedSeed 13)) 0 = true := by
  decide +kernel

theorem check00070 :
    visit (shift 23 1 13) 1 [] (masks 23 (markedSeed 13)) 6 = true :=
  visit_of_node_check check00069 check00068

theorem check00071 :
    visit (shift 23 1 14) 1 [] (masks 23 (markedSeed 14)) 6 = true := by
  decide +kernel

theorem check00072 :
    childrenOK (shift 23 1 15) [] (masks 23 (markedSeed 15)) 5 1 11 = true := by
  decide +kernel

theorem check00073 :
    childrenOK (shift 23 1 15) [] (masks 23 (markedSeed 15)) 5 12 11 = true := by
  decide +kernel

theorem check00074 :
    childrenOK (shift 23 1 15) [] (masks 23 (markedSeed 15)) 5 1 22 = true :=
  childrenOK_append check00072 check00073

theorem check00075 :
    visit (shift 23 1 15) 1 [] (masks 23 (markedSeed 15)) 0 = true := by
  decide +kernel

theorem check00076 :
    visit (shift 23 1 15) 1 [] (masks 23 (markedSeed 15)) 6 = true :=
  visit_of_node_check check00075 check00074

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
