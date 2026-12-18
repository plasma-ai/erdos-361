module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0000

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00005 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 6 4 = true := by
  decide +kernel

theorem check00006 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 1 9 = true :=
  childrenOK_append check00004 check00005

theorem check00007 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 10 12 = true := by
  decide +kernel

theorem check00008 :
    childrenOK (shift 22 2 0) [] (masks 22 (markedSeed 0)) 5 1 21 = true :=
  childrenOK_append check00006 check00007

theorem check00009 :
    visit (shift 22 2 0) 1 [] (masks 22 (markedSeed 0)) 0 = true := by
  decide +kernel

theorem check00010 :
    visit (shift 22 2 0) 1 [] (masks 22 (markedSeed 0)) 6 = true :=
  visit_of_node_check check00009 check00008

theorem check00011 :
    visit (shift 22 2 1) 1 [] (masks 22 (markedSeed 1)) 5 = true := by
  decide +kernel

theorem check00012 :
    visit (shift 22 2 2) 1 [] (masks 22 (markedSeed 2)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
