module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00087 :
    childrenOK (shift 23 1 18) [] (masks 23 (markedSeed 18)) 5 1 6 = true := by
  decide +kernel

theorem check00088 :
    childrenOK (shift 23 1 18) [] (masks 23 (markedSeed 18)) 5 7 16 = true := by
  decide +kernel

theorem check00089 :
    childrenOK (shift 23 1 18) [] (masks 23 (markedSeed 18)) 5 1 22 = true :=
  childrenOK_append check00087 check00088

theorem check00090 :
    visit (shift 23 1 18) 1 [] (masks 23 (markedSeed 18)) 0 = true := by
  decide +kernel

theorem check00091 :
    visit (shift 23 1 18) 1 [] (masks 23 (markedSeed 18)) 6 = true :=
  visit_of_node_check check00090 check00089

theorem check00092 :
    childrenOK (shift 23 1 19) [] (masks 23 (markedSeed 19)) 5 1 6 = true := by
  decide +kernel

theorem check00093 :
    childrenOK (shift 23 1 19) [] (masks 23 (markedSeed 19)) 5 7 16 = true := by
  decide +kernel

theorem check00094 :
    childrenOK (shift 23 1 19) [] (masks 23 (markedSeed 19)) 5 1 22 = true :=
  childrenOK_append check00092 check00093

theorem check00095 :
    visit (shift 23 1 19) 1 [] (masks 23 (markedSeed 19)) 0 = true := by
  decide +kernel

theorem check00096 :
    visit (shift 23 1 19) 1 [] (masks 23 (markedSeed 19)) 6 = true :=
  visit_of_node_check check00095 check00094

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
