module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0024
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00204 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 10 16 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00205 :
    childrenOK (shift 26 2 15) [] (masks 26 (markedSeed 15)) 6 1 25 = true :=
  childrenOK_append check00203 check00204

theorem check00206 :
    visit (shift 26 2 15) 1 [] (masks 26 (markedSeed 15)) 0 = true := by
  rw [shift_eq_cached015]
  decide +kernel

theorem check00207 :
    visit (shift 26 2 15) 1 [] (masks 26 (markedSeed 15)) 7 = true :=
  visit_of_node_check check00206 check00205

theorem check00208 :
    visit (shift 26 2 16) 1 [] (masks 26 (markedSeed 16)) 7 = true := by
  decide +kernel

theorem check00209 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 1 = true := by
  decide +kernel

theorem check00210 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 2 2 = true := by
  decide +kernel

theorem check00211 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 3 = true :=
  childrenOK_append check00209 check00210

theorem check00212 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 4 1 = true := by
  decide +kernel

theorem check00213 :
    childrenOK (shift 26 2 17) [] (masks 26 (markedSeed 17)) 6 1 4 = true :=
  childrenOK_append check00211 check00212

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
