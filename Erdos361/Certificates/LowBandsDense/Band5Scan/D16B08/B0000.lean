module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D16B08

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    visit (shift 16 8 0) 1 [] (masks 16 (markedSeed 0)) 4 = true := by
  decide +kernel

theorem check00001 :
    visit (shift 16 8 1) 1 [] (masks 16 (markedSeed 1)) 3 = true := by
  decide +kernel

theorem check00002 :
    visit (shift 16 8 2) 1 [] (masks 16 (markedSeed 2)) 3 = true := by
  decide +kernel

theorem check00003 :
    visit (shift 16 8 3) 1 [] (masks 16 (markedSeed 3)) 3 = true := by
  decide +kernel

theorem check00004 :
    visit (shift 16 8 4) 1 [] (masks 16 (markedSeed 4)) 3 = true := by
  decide +kernel

theorem check00005 :
    visit (shift 16 8 5) 1 [] (masks 16 (markedSeed 5)) 3 = true := by
  decide +kernel

theorem check00006 :
    visit (shift 16 8 6) 1 [] (masks 16 (markedSeed 6)) 3 = true := by
  decide +kernel

theorem check00007 :
    visit (shift 16 8 7) 1 [] (masks 16 (markedSeed 7)) 3 = true := by
  decide +kernel

theorem check00008 :
    visit (shift 16 8 8) 1 [] (masks 16 (markedSeed 8)) 3 = true := by
  decide +kernel

theorem check00009 :
    visit (shift 16 8 9) 1 [] (masks 16 (markedSeed 9)) 3 = true := by
  decide +kernel

theorem check00010 :
    visit (shift 16 8 10) 1 [] (masks 16 (markedSeed 10)) 3 = true := by
  decide +kernel

theorem check00011 :
    visit (shift 16 8 11) 1 [] (masks 16 (markedSeed 11)) 3 = true := by
  decide +kernel

theorem check00012 :
    visit (shift 16 8 12) 1 [] (masks 16 (markedSeed 12)) 3 = true := by
  decide +kernel

theorem check00013 :
    visit (shift 16 8 13) 1 [] (masks 16 (markedSeed 13)) 3 = true := by
  decide +kernel

theorem check00014 :
    visit (shift 16 8 14) 1 [] (masks 16 (markedSeed 14)) 3 = true := by
  decide +kernel

theorem check00015 :
    visit (shift 16 8 15) 1 [] (masks 16 (markedSeed 15)) 3 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D16B08
