module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00107 :
    visit (shift 23 1 22) 1 [] (masks 23 (markedSeed 22)) 6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
