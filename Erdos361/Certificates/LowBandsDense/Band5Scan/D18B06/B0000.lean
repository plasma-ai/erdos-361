module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00000 :
    visit (shift 18 6 0) 1 [] (masks 18 (markedSeed 0)) 5 = true := by
  decide +kernel

theorem check00001 :
    visit (shift 18 6 1) 1 [] (masks 18 (markedSeed 1)) 4 = true := by
  decide +kernel

theorem check00002 :
    visit (shift 18 6 2) 1 [] (masks 18 (markedSeed 2)) 4 = true := by
  decide +kernel

theorem check00003 :
    visit (shift 18 6 3) 1 [] (masks 18 (markedSeed 3)) 4 = true := by
  decide +kernel

theorem check00004 :
    visit (shift 18 6 4) 1 [] (masks 18 (markedSeed 4)) 4 = true := by
  decide +kernel

theorem check00005 :
    visit (shift 18 6 5) 1 [] (masks 18 (markedSeed 5)) 4 = true := by
  decide +kernel

theorem check00006 :
    visit (shift 18 6 6) 1 [] (masks 18 (markedSeed 6)) 4 = true := by
  decide +kernel

theorem check00007 :
    visit (shift 18 6 7) 1 [] (masks 18 (markedSeed 7)) 4 = true := by
  decide +kernel

theorem check00008 :
    visit (shift 18 6 8) 1 [] (masks 18 (markedSeed 8)) 4 = true := by
  decide +kernel

theorem check00009 :
    visit (shift 18 6 9) 1 [] (masks 18 (markedSeed 9)) 4 = true := by
  decide +kernel

theorem check00010 :
    visit (shift 18 6 10) 1 [] (masks 18 (markedSeed 10)) 4 = true := by
  decide +kernel

theorem check00011 :
    visit (shift 18 6 11) 1 [] (masks 18 (markedSeed 11)) 4 = true := by
  decide +kernel

theorem check00012 :
    visit (shift 18 6 12) 1 [] (masks 18 (markedSeed 12)) 4 = true := by
  decide +kernel

theorem check00013 :
    visit (shift 18 6 13) 1 [] (masks 18 (markedSeed 13)) 4 = true := by
  decide +kernel

theorem check00014 :
    visit (shift 18 6 14) 1 [] (masks 18 (markedSeed 14)) 4 = true := by
  decide +kernel

theorem check00015 :
    visit (shift 18 6 15) 1 [] (masks 18 (markedSeed 15)) 4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06
