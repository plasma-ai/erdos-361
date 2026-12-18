module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D08B04

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    visit (shift 8 4 0) 1 [] (masks 8 (markedSeed 0)) 2 = true := by
  decide +kernel

theorem check00001 :
    visit (shift 8 4 1) 1 [] (masks 8 (markedSeed 1)) 1 = true := by
  decide +kernel

theorem check00002 :
    visit (shift 8 4 2) 1 [] (masks 8 (markedSeed 2)) 1 = true := by
  decide +kernel

theorem check00003 :
    visit (shift 8 4 3) 1 [] (masks 8 (markedSeed 3)) 1 = true := by
  decide +kernel

theorem check00004 :
    visit (shift 8 4 4) 1 [] (masks 8 (markedSeed 4)) 1 = true := by
  decide +kernel

theorem check00005 :
    visit (shift 8 4 5) 1 [] (masks 8 (markedSeed 5)) 1 = true := by
  decide +kernel

theorem check00006 :
    visit (shift 8 4 6) 1 [] (masks 8 (markedSeed 6)) 1 = true := by
  decide +kernel

theorem check00007 :
    visit (shift 8 4 7) 1 [] (masks 8 (markedSeed 7)) 1 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D08B04
