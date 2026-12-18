module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    childrenOK (shift 19 1 0) [] (masks 19 (markedSeed 0)) 4 1 7 = true := by
  decide +kernel

theorem check00001 :
    childrenOK (shift 19 1 0) [] (masks 19 (markedSeed 0)) 4 8 11 = true := by
  decide +kernel

theorem check00002 :
    childrenOK (shift 19 1 0) [] (masks 19 (markedSeed 0)) 4 1 18 = true :=
  childrenOK_append check00000 check00001

theorem check00003 :
    visit (shift 19 1 0) 1 [] (masks 19 (markedSeed 0)) 0 = true := by
  decide +kernel

theorem check00004 :
    visit (shift 19 1 0) 1 [] (masks 19 (markedSeed 0)) 5 = true :=
  visit_of_node_check check00003 check00002

theorem check00005 :
    visit (shift 19 1 1) 1 [] (masks 19 (markedSeed 1)) 4 = true := by
  decide +kernel

theorem check00006 :
    visit (shift 19 1 2) 1 [] (masks 19 (markedSeed 2)) 4 = true := by
  decide +kernel

theorem check00007 :
    visit (shift 19 1 3) 1 [] (masks 19 (markedSeed 3)) 4 = true := by
  decide +kernel

theorem check00008 :
    visit (shift 19 1 4) 1 [] (masks 19 (markedSeed 4)) 4 = true := by
  decide +kernel

theorem check00009 :
    visit (shift 19 1 5) 1 [] (masks 19 (markedSeed 5)) 4 = true := by
  decide +kernel

theorem check00010 :
    visit (shift 19 1 6) 1 [] (masks 19 (markedSeed 6)) 4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01
