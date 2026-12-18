module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00038 :
    visit (shift 22 2 16) 1 [] (masks 22 (markedSeed 16)) 5 = true := by
  decide +kernel

theorem check00039 :
    visit (shift 22 2 17) 1 [] (masks 22 (markedSeed 17)) 5 = true := by
  decide +kernel

theorem check00040 :
    visit (shift 22 2 18) 1 [] (masks 22 (markedSeed 18)) 5 = true := by
  decide +kernel

theorem check00041 :
    visit (shift 22 2 19) 1 [] (masks 22 (markedSeed 19)) 5 = true := by
  decide +kernel

theorem check00042 :
    visit (shift 22 2 20) 1 [] (masks 22 (markedSeed 20)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
