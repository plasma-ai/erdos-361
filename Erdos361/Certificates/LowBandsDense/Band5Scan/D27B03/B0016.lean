module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0015
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00138 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 13 14 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00139 :
    childrenOK (shift 27 3 5) [] (masks 27 (markedSeed 5)) 6 1 26 = true :=
  childrenOK_append check00137 check00138

theorem check00140 :
    visit (shift 27 3 5) 1 [] (masks 27 (markedSeed 5)) 0 = true := by
  rw [shift_eq_cached005]
  decide +kernel

theorem check00141 :
    visit (shift 27 3 5) 1 [] (masks 27 (markedSeed 5)) 7 = true :=
  visit_of_node_check check00140 check00139

theorem check00142 :
    visit (shift 27 3 6) 1 [] (masks 27 (markedSeed 6)) 7 = true := by
  decide +kernel

theorem check00143 :
    childrenOK (shift 27 3 7) [1] (adjoin 27 1 (masks 27 (markedSeed 7))) 5 2 10 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00144 :
    childrenOK (shift 27 3 7) [1] (adjoin 27 1 (masks 27 (markedSeed 7))) 5 12 15 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00145 :
    childrenOK (shift 27 3 7) [1] (adjoin 27 1 (masks 27 (markedSeed 7))) 5 2 25 = true :=
  childrenOK_append check00143 check00144

theorem check00146 :
    visit (shift 27 3 7) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 7))) 0 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00147 :
    visit (shift 27 3 7) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 7))) 6 = true :=
  visit_of_node_check check00146 check00145

theorem check00148 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00147

theorem check00149 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 2 2 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00150 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 3 = true :=
  childrenOK_append check00148 check00149

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
