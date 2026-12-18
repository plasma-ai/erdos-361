module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D09B03

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    visit (shift 9 3 0) 1 [] (masks 9 (markedSeed 0)) 2 = true := by
  decide +kernel

theorem check00001 :
    visit (shift 9 3 1) 1 [] (masks 9 (markedSeed 1)) 1 = true := by
  decide +kernel

theorem check00002 :
    visit (shift 9 3 2) 1 [] (masks 9 (markedSeed 2)) 1 = true := by
  decide +kernel

theorem check00003 :
    visit (shift 9 3 3) 1 [] (masks 9 (markedSeed 3)) 1 = true := by
  decide +kernel

theorem check00004 :
    visit (shift 9 3 4) 1 [] (masks 9 (markedSeed 4)) 1 = true := by
  decide +kernel

theorem check00005 :
    visit (shift 9 3 5) 1 [] (masks 9 (markedSeed 5)) 1 = true := by
  decide +kernel

theorem check00006 :
    visit (shift 9 3 6) 1 [] (masks 9 (markedSeed 6)) 1 = true := by
  decide +kernel

theorem check00007 :
    visit (shift 9 3 7) 1 [] (masks 9 (markedSeed 7)) 1 = true := by
  decide +kernel

theorem check00008 :
    visit (shift 9 3 8) 1 [] (masks 9 (markedSeed 8)) 1 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D09B03
