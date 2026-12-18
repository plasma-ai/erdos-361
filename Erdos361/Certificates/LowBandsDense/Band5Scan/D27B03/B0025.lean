module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00224 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 1 3 = true := by
  decide +kernel

theorem check00225 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 4 3 = true := by
  decide +kernel

theorem check00226 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 1 6 = true :=
  childrenOK_append check00224 check00225

theorem check00227 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 7 11 = true := by
  decide +kernel

theorem check00228 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 1 17 = true :=
  childrenOK_append check00226 check00227

theorem check00229 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 18 9 = true := by
  decide +kernel

theorem check00230 :
    childrenOK (shift 27 3 12) [] (masks 27 (markedSeed 12)) 6 1 26 = true :=
  childrenOK_append check00228 check00229

theorem check00231 :
    visit (shift 27 3 12) 1 [] (masks 27 (markedSeed 12)) 0 = true := by
  decide +kernel

theorem check00232 :
    visit (shift 27 3 12) 1 [] (masks 27 (markedSeed 12)) 7 = true :=
  visit_of_node_check check00231 check00230

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03
