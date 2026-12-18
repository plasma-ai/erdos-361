module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00017 :
    childrenOK (shift 22 2 7) [] (masks 22 (markedSeed 7)) 4 1 12 = true := by
  decide +kernel

theorem check00018 :
    childrenOK (shift 22 2 7) [] (masks 22 (markedSeed 7)) 4 13 9 = true := by
  decide +kernel

theorem check00019 :
    childrenOK (shift 22 2 7) [] (masks 22 (markedSeed 7)) 4 1 21 = true :=
  childrenOK_append check00017 check00018

theorem check00020 :
    visit (shift 22 2 7) 1 [] (masks 22 (markedSeed 7)) 0 = true := by
  decide +kernel

theorem check00021 :
    visit (shift 22 2 7) 1 [] (masks 22 (markedSeed 7)) 5 = true :=
  visit_of_node_check check00020 check00019

theorem check00022 :
    visit (shift 22 2 8) 1 [] (masks 22 (markedSeed 8)) 5 = true := by
  decide +kernel

theorem check00023 :
    visit (shift 22 2 9) 1 [] (masks 22 (markedSeed 9)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
