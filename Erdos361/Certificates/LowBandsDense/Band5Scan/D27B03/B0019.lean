module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0018
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00167 :
    childrenOK (shift 27 3 8) [2] (adjoin 27 2 (masks 27 (markedSeed 8))) 5 3 16 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00168 :
    childrenOK (shift 27 3 8) [2] (adjoin 27 2 (masks 27 (markedSeed 8))) 5 19 8 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00169 :
    childrenOK (shift 27 3 8) [2] (adjoin 27 2 (masks 27 (markedSeed 8))) 5 3 24 = true :=
  childrenOK_append check00167 check00168

theorem check00170 :
    visit (shift 27 3 8) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 8))) 0 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00171 :
    visit (shift 27 3 8) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 8))) 6 = true :=
  visit_of_node_check check00170 check00169

theorem check00172 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00171

theorem check00173 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 2 = true :=
  childrenOK_append check00166 check00172

theorem check00174 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 3 1 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00175 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 3 = true :=
  childrenOK_append check00173 check00174

theorem check00176 :
    childrenOK (shift 27 3 8) [4] (adjoin 27 4 (masks 27 (markedSeed 8))) 5 5 14 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00177 :
    childrenOK (shift 27 3 8) [4] (adjoin 27 4 (masks 27 (markedSeed 8))) 5 19 8 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00178 :
    childrenOK (shift 27 3 8) [4] (adjoin 27 4 (masks 27 (markedSeed 8))) 5 5 22 = true :=
  childrenOK_append check00176 check00177

theorem check00179 :
    visit (shift 27 3 8) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 8))) 0 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00180 :
    visit (shift 27 3 8) 5 [4] (adjoin 27 4 (masks 27 (markedSeed 8))) 6 = true :=
  visit_of_node_check check00179 check00178

theorem check00181 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 4 1 = true :=
  childrenOK_singleton_of_child check00180

theorem check00182 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 4 = true :=
  childrenOK_append check00175 check00181

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
