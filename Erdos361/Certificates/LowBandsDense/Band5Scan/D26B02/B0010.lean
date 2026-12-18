module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0009
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00086 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 5 2 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00087 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 6 = true :=
  childrenOK_append check00085 check00086

theorem check00088 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 7 3 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00089 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 9 = true :=
  childrenOK_append check00087 check00088

theorem check00090 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 10 16 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00091 :
    childrenOK (shift 26 2 3) [] (masks 26 (markedSeed 3)) 6 1 25 = true :=
  childrenOK_append check00089 check00090

theorem check00092 :
    visit (shift 26 2 3) 1 [] (masks 26 (markedSeed 3)) 0 = true := by
  rw [shift_eq_cached003]
  decide +kernel

theorem check00093 :
    visit (shift 26 2 3) 1 [] (masks 26 (markedSeed 3)) 7 = true :=
  visit_of_node_check check00092 check00091

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
