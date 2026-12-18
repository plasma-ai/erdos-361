module

public import Erdos361.Exact.OuterLowTopsSlack
public import Erdos361.Certificates.LowBandsDense.Band9Top.D31B1
public import Erdos361.Certificates.LowBandsDense.Band9Top.D32B8
public import Erdos361.Certificates.LowBandsDense.Band9Top.D32B16
public import Erdos361.Certificates.LowBandsDense.Band9Top.D34B2
public import Erdos361.Certificates.LowBandsDense.Band9Top.D37B1
public import Erdos361.Certificates.LowBandsDense.Band9Top.D38B2
public import Erdos361.Certificates.LowBandsDense.Band9Top.D39B3
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D16B8
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D19B1
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D23B1
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D25B5
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D26B2
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D27B9
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D29B1

/-! # Band-nine packing certificates at the stricter cap -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterSlack

open Certificates.LowBandsDense

set_option maxHeartbeats 12000000

theorem check9Top31_1 :
    recheck 31 3 55 1000000 110000001 Band9Top.certs31_1 = true := by
  decide +kernel

theorem check9Top32_8 :
    recheck 32 3 55 1000000 110000001 Band9Top.certs32_8 = true := by
  decide +kernel

theorem check9Top32_16 :
    recheck 32 3 55 1000000 110000001 Band9Top.certs32_16 = true := by
  decide +kernel

theorem check9Top34_2 :
    recheck 34 3 55 1000000 110000001 Band9Top.certs34_2 = true := by
  decide +kernel

theorem check9Top37_1 :
    recheck 37 3 55 1000000 110000001 Band9Top.certs37_1 = true := by
  decide +kernel

theorem check9Top38_2 :
    recheck 38 3 55 1000000 110000001 Band9Top.certs38_2 = true := by
  decide +kernel

theorem check9Top39_3 :
    recheck 39 3 55 1000000 110000001 Band9Top.certs39_3 = true := by
  decide +kernel

theorem check9Shifted16_8 :
    recheck 16 3 55 1000000 110000001 Band9Shifted.certs16_8 = true := by
  decide +kernel

theorem check9Shifted19_1 :
    recheck 19 3 55 1000000 110000001 Band9Shifted.certs19_1 = true := by
  decide +kernel

theorem check9Shifted23_1 :
    recheck 23 3 55 1000000 110000001 Band9Shifted.certs23_1 = true := by
  decide +kernel

theorem check9Shifted25_5 :
    recheck 25 3 55 1000000 110000001 Band9Shifted.certs25_5 = true := by
  decide +kernel

theorem check9Shifted26_2 :
    recheck 26 3 55 1000000 110000001 Band9Shifted.certs26_2 = true := by
  decide +kernel

theorem check9Shifted27_9 :
    recheck 27 3 55 1000000 110000001 Band9Shifted.certs27_9 = true := by
  decide +kernel

theorem check9Shifted29_1 :
    recheck 29 3 55 1000000 110000001 Band9Shifted.certs29_1 = true := by
  decide +kernel

end Erdos361.Reciprocal.OuterSlack
