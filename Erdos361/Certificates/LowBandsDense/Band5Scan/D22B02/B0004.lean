module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00024 :
    visit (shift 22 2 10) 1 [] (masks 22 (markedSeed 10)) 5 = true := by
  decide +kernel

theorem check00025 :
    childrenOK (shift 22 2 11) [] (masks 22 (markedSeed 11)) 4 1 14 = true := by
  decide +kernel

theorem check00026 :
    childrenOK (shift 22 2 11) [] (masks 22 (markedSeed 11)) 4 15 7 = true := by
  decide +kernel

theorem check00027 :
    childrenOK (shift 22 2 11) [] (masks 22 (markedSeed 11)) 4 1 21 = true :=
  childrenOK_append check00025 check00026

theorem check00028 :
    visit (shift 22 2 11) 1 [] (masks 22 (markedSeed 11)) 0 = true := by
  decide +kernel

theorem check00029 :
    visit (shift 22 2 11) 1 [] (masks 22 (markedSeed 11)) 5 = true :=
  visit_of_node_check check00028 check00027

theorem check00030 :
    visit (shift 22 2 12) 1 [] (masks 22 (markedSeed 12)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
