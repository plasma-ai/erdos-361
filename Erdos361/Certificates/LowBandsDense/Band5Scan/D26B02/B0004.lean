module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.Caps0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00038 :
    childrenOK (shift 26 2 0) [6] (adjoin 26 6 (masks 26 (markedSeed 0))) 6 7 12 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00039 :
    childrenOK (shift 26 2 0) [6] (adjoin 26 6 (masks 26 (markedSeed 0))) 6 19 7 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00040 :
    childrenOK (shift 26 2 0) [6] (adjoin 26 6 (masks 26 (markedSeed 0))) 6 7 19 = true :=
  childrenOK_append check00038 check00039

theorem check00041 :
    visit (shift 26 2 0) 7 [6] (adjoin 26 6 (masks 26 (markedSeed 0))) 0 = true := by
  rw [shift_eq_cached000]
  decide +kernel

theorem check00042 :
    visit (shift 26 2 0) 7 [6] (adjoin 26 6 (masks 26 (markedSeed 0))) 7 = true :=
  visit_of_node_check check00041 check00040

theorem check00043 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 6 1 = true :=
  childrenOK_singleton_of_child check00042

theorem check00044 :
    childrenOK (shift 26 2 0) [] (masks 26 (markedSeed 0)) 7 1 6 = true :=
  childrenOK_append check00037 check00043

theorem check00045 :
    childrenOK (shift 26 2 0) [7] (adjoin 26 7 (masks 26 (markedSeed 0))) 6 8 3 = true := by
  rw [shift_eq_cached000]
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
