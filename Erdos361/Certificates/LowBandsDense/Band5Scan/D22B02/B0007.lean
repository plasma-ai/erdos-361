module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check00043 :
    visit (shift 22 2 21) 1 [] (masks 22 (markedSeed 21)) 5 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
