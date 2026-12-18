module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00088 :
    childrenOK (shift 27 3 4) [1] (adjoin 27 1 (masks 27 (markedSeed 4))) 5 2 13 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00089 :
    childrenOK (shift 27 3 4) [1] (adjoin 27 1 (masks 27 (markedSeed 4))) 5 15 12 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00090 :
    childrenOK (shift 27 3 4) [1] (adjoin 27 1 (masks 27 (markedSeed 4))) 5 2 25 = true :=
  childrenOK_append check00088 check00089

theorem check00091 :
    visit (shift 27 3 4) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 4))) 0 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00092 :
    visit (shift 27 3 4) 2 [1] (adjoin 27 1 (masks 27 (markedSeed 4))) 6 = true :=
  visit_of_node_check check00091 check00090

theorem check00093 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00092

theorem check00094 :
    childrenOK (shift 27 3 4) [2] (adjoin 27 2 (masks 27 (markedSeed 4))) 5 3 22 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00095 :
    childrenOK (shift 27 3 4) [2] (adjoin 27 2 (masks 27 (markedSeed 4))) 5 25 2 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00096 :
    childrenOK (shift 27 3 4) [2] (adjoin 27 2 (masks 27 (markedSeed 4))) 5 3 24 = true :=
  childrenOK_append check00094 check00095

theorem check00097 :
    visit (shift 27 3 4) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 4))) 0 = true := by
  rw [shift_eq_cached004]
  decide +kernel

theorem check00098 :
    visit (shift 27 3 4) 3 [2] (adjoin 27 2 (masks 27 (markedSeed 4))) 6 = true :=
  visit_of_node_check check00097 check00096

theorem check00099 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 2 1 = true :=
  childrenOK_singleton_of_child check00098

theorem check00100 :
    childrenOK (shift 27 3 4) [] (masks 27 (markedSeed 4)) 6 1 2 = true :=
  childrenOK_append check00093 check00099

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
