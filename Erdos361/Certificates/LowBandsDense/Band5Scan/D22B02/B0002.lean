module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00013 :
    visit (shift 22 2 3) 1 [] (masks 22 (markedSeed 3)) 5 = true := by
  decide +kernel

theorem check00014 :
    visit (shift 22 2 4) 1 [] (masks 22 (markedSeed 4)) 5 = true := by
  decide +kernel

theorem check00015 :
    visit (shift 22 2 5) 1 [] (masks 22 (markedSeed 5)) 5 = true := by
  decide +kernel

theorem check00016 :
    visit (shift 22 2 6) 1 [] (masks 22 (markedSeed 6)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
