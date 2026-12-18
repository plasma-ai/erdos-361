module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00113 :
    childrenOK (shift 27 3 5) [1] (adjoin 27 1 (masks 27 (markedSeed 5))) 5 2 9 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00114 :
    childrenOK (shift 27 3 5) [1] (adjoin 27 1 (masks 27 (markedSeed 5))) 5 11 16 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00115 :
    childrenOK (shift 27 3 5) [1] (adjoin 27 1 (masks 27 (markedSeed 5))) 5 2 25 = true :=
  childrenOK_append check00113 check00114

theorem check00116 :
    visit (shift 27 3 5) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 5))) 0 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00117 :
    visit (shift 27 3 5) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 5))) 6 = true :=
  visit_of_node_check check00116 check00115

theorem check00118 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00117

theorem check00119 :
    childrenOK (shift 27 3 5) [2] (adjoin 27 2 (masks 27 (markedSeed 5))) 5 3 14 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00120 :
    childrenOK (shift 27 3 5) [2] (adjoin 27 2 (masks 27 (markedSeed 5))) 5 17 10 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00121 :
    childrenOK (shift 27 3 5) [2] (adjoin 27 2 (masks 27 (markedSeed 5))) 5 3 24 = true :=
  childrenOK_append check00119 check00120

theorem check00122 :
    visit (shift 27 3 5) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 5))) 0 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00123 :
    visit (shift 27 3 5) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 5))) 6 = true :=
  visit_of_node_check check00122 check00121

theorem check00124 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00123

theorem check00125 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 2 = true :=
  childrenOK_append check00118 check00124

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
