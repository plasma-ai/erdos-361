module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00011 :
    visit (shift 19 1 7) 1 [] (masks 19 (markedSeed 7)) 4 = true := by
  decide +kernel

theorem check00012 :
    visit (shift 19 1 8) 1 [] (masks 19 (markedSeed 8)) 4 = true := by
  decide +kernel

theorem check00013 :
    visit (shift 19 1 9) 1 [] (masks 19 (markedSeed 9)) 4 = true := by
  decide +kernel

theorem check00014 :
    visit (shift 19 1 10) 1 [] (masks 19 (markedSeed 10)) 4 = true := by
  decide +kernel

theorem check00015 :
    visit (shift 19 1 11) 1 [] (masks 19 (markedSeed 11)) 4 = true := by
  decide +kernel

theorem check00016 :
    visit (shift 19 1 12) 1 [] (masks 19 (markedSeed 12)) 4 = true := by
  decide +kernel

theorem check00017 :
    visit (shift 19 1 13) 1 [] (masks 19 (markedSeed 13)) 4 = true := by
  decide +kernel

theorem check00018 :
    visit (shift 19 1 14) 1 [] (masks 19 (markedSeed 14)) 4 = true := by
  decide +kernel

theorem check00019 :
    visit (shift 19 1 15) 1 [] (masks 19 (markedSeed 15)) 4 = true := by
  decide +kernel

theorem check00020 :
    visit (shift 19 1 16) 1 [] (masks 19 (markedSeed 16)) 4 = true := by
  decide +kernel

theorem check00021 :
    visit (shift 19 1 17) 1 [] (masks 19 (markedSeed 17)) 4 = true := by
  decide +kernel

theorem check00022 :
    visit (shift 19 1 18) 1 [] (masks 19 (markedSeed 18)) 4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01
