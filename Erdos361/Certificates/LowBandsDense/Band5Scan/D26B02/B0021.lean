module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0020
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00167 :
    childrenOK (shift 26 2 12) [] (masks 26 (markedSeed 12)) 6 7 19 = true := by
  decide +kernel

theorem check00168 :
    childrenOK (shift 26 2 12) [] (masks 26 (markedSeed 12)) 6 1 25 = true :=
  childrenOK_append check00166 check00167

theorem check00169 :
    visit (shift 26 2 12) 1 [] (masks 26 (markedSeed 12)) 0 = true := by
  decide +kernel

theorem check00170 :
    visit (shift 26 2 12) 1 [] (masks 26 (markedSeed 12)) 7 = true :=
  visit_of_node_check check00169 check00168

theorem check00171 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 2 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00172 :
    childrenOK (shift 26 2 13) [3] (adjoin 26 3 (masks 26 (markedSeed 13))) 5 4 12 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00173 :
    childrenOK (shift 26 2 13) [3] (adjoin 26 3 (masks 26 (markedSeed 13))) 5 16 10 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00174 :
    childrenOK (shift 26 2 13) [3] (adjoin 26 3 (masks 26 (markedSeed 13))) 5 4 22 = true :=
  childrenOK_append check00172 check00173

theorem check00175 :
    visit (shift 26 2 13) 4 [3] (adjoin 26 3 (masks 26 (markedSeed 13))) 0 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00176 :
    visit (shift 26 2 13) 4 [3] (adjoin 26 3 (masks 26 (markedSeed 13))) 6 = true :=
  visit_of_node_check check00175 check00174

theorem check00177 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 3 1 = true :=
  childrenOK_singleton_of_child check00176

theorem check00178 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 3 = true :=
  childrenOK_append check00171 check00177

theorem check00179 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 4 1 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00180 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 4 = true :=
  childrenOK_append check00178 check00179

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
