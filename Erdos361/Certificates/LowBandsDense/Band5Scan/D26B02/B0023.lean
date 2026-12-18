module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0022
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00185 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 8 8 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00186 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 15 = true :=
  childrenOK_append check00184 check00185

theorem check00187 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 16 10 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00188 :
    childrenOK (shift 26 2 13) [] (masks 26 (markedSeed 13)) 6 1 25 = true :=
  childrenOK_append check00186 check00187

theorem check00189 :
    visit (shift 26 2 13) 1 [] (masks 26 (markedSeed 13)) 0 = true := by
  rw [shift_eq_cached013]
  decide +kernel

theorem check00190 :
    visit (shift 26 2 13) 1 [] (masks 26 (markedSeed 13)) 7 = true :=
  visit_of_node_check check00189 check00188

theorem check00191 :
    visit (shift 26 2 14) 1 [] (masks 26 (markedSeed 14)) 7 = true := by
  decide +kernel

theorem check00192 :
    childrenOK (shift 26 2 15) [1] (adjoin 26 1 (masks 26 (markedSeed 15))) 5 2 17 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00193 :
    childrenOK (shift 26 2 15) [1] (adjoin 26 1 (masks 26 (markedSeed 15))) 5 19 7 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00194 :
    childrenOK (shift 26 2 15) [1] (adjoin 26 1 (masks 26 (markedSeed 15))) 5 2 24 = true :=
  childrenOK_append check00192 check00193

theorem check00195 :
    visit (shift 26 2 15) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 15))) 0 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00196 :
    visit (shift 26 2 15) 2 [1] (adjoin 26 1 (masks 26 (markedSeed 15))) 6 = true :=
  visit_of_node_check check00195 check00194

theorem check00197 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 1 1 = true :=
  childrenOK_singleton_of_child check00196

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
