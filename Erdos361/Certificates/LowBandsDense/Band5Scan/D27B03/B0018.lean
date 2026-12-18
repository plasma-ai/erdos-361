module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0017
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0001

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00157 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 10 2 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00158 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 11 = true :=
  childrenOK_append check00156 check00157

theorem check00159 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 12 15 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00160 :
    childrenOK (shift 27 3 7) [] (masks 27 (markedSeed 7)) 6 1 26 = true :=
  childrenOK_append check00158 check00159

theorem check00161 :
    visit (shift 27 3 7) 1 [] (masks 27 (markedSeed 7)) 0 = true := by
  rw [shift_eq_cached007]
  decide +kernel

theorem check00162 :
    visit (shift 27 3 7) 1 [] (masks 27 (markedSeed 7)) 7 = true :=
  visit_of_node_check check00161 check00160

theorem check00163 :
    childrenOK (shift 27 3 8) [1] (adjoin 27 1 (masks 27 (markedSeed 8))) 5 2 25 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00164 :
    visit (shift 27 3 8) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 8))) 0 = true := by
  rw [shift_eq_cached008]
  decide +kernel

theorem check00165 :
    visit (shift 27 3 8) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 8))) 6 = true :=
  visit_of_node_check check00164 check00163

theorem check00166 :
    childrenOK (shift 27 3 8) [] (masks 27 (markedSeed 8)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00165

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
