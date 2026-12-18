module

public import Erdos361.Exact.OuterLowTopsSlack
public import Erdos361.Certificates.LowBandsDense.Band8Top.D31B1
public import Erdos361.Certificates.LowBandsDense.Band8Top.D32B8
public import Erdos361.Certificates.LowBandsDense.Band8Top.D32B16
public import Erdos361.Certificates.LowBandsDense.Band8Top.D34B2
public import Erdos361.Certificates.LowBandsDense.Band8Top.D37B1
public import Erdos361.Certificates.LowBandsDense.Band8Top.D38B2
public import Erdos361.Certificates.LowBandsDense.Band8Top.D39B3
public import Erdos361.Certificates.LowBandsDense.Band8Top.D41B1
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D16B8
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D17B1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D19B1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D23B1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D25B5
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1

/-! # Band-eight packing certificates at the stricter cap -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterSlack

open Certificates.LowBandsDense

set_option maxHeartbeats 12000000

theorem check8Top31_1 :
    recheck 31 11 180 1000000 90000001 Band8Top.certs31_1 = true := by
  decide +kernel

theorem check8Top32_8 :
    recheck 32 11 180 1000000 90000001 Band8Top.certs32_8 = true := by
  decide +kernel

theorem check8Top32_16 :
    recheck 32 11 180 1000000 90000001 Band8Top.certs32_16 = true := by
  decide +kernel

theorem check8Top34_2 :
    recheck 34 11 180 1000000 90000001 Band8Top.certs34_2 = true := by
  decide +kernel

theorem check8Top37_1 :
    recheck 37 11 180 1000000 90000001 Band8Top.certs37_1 = true := by
  decide +kernel

theorem check8Top38_2 :
    recheck 38 11 180 1000000 90000001 Band8Top.certs38_2 = true := by
  decide +kernel

theorem check8Top39_3 :
    recheck 39 11 180 1000000 90000001 Band8Top.certs39_3 = true := by
  decide +kernel

theorem check8Top41_1 :
    recheck 41 11 180 1000000 90000001 Band8Top.certs41_1 = true := by
  decide +kernel

theorem check8Top43_1 :
    recheck 43 11 180 1000000 90000001 Band8Top.certs43_1 = true := by
  decide +kernel

theorem check8Shifted16_8 :
    recheck 16 11 180 1000000 90000001 Band8Shifted.certs16_8 = true := by
  decide +kernel

theorem check8Shifted17_1 :
    recheck 17 11 180 1000000 90000001 Band8Shifted.certs17_1 = true := by
  decide +kernel

theorem check8Shifted19_1 :
    recheck 19 11 180 1000000 90000001 Band8Shifted.certs19_1 = true := by
  decide +kernel

theorem check8Shifted23_1 :
    recheck 23 11 180 1000000 90000001 Band8Shifted.certs23_1 = true := by
  decide +kernel

theorem check8Shifted25_5 :
    recheck 25 11 180 1000000 90000001 Band8Shifted.certs25_5 = true := by
  decide +kernel

theorem check8Shifted26_2 :
    recheck 26 11 180 1000000 90000001 Band8Shifted.certs26_2 = true := by
  decide +kernel

theorem check8Shifted27_9 :
    recheck 27 11 180 1000000 90000001 Band8Shifted.certs27_9 = true := by
  decide +kernel

theorem check8Shifted29_1 :
    recheck 29 11 180 1000000 90000001 Band8Shifted.certs29_1 = true := by
  decide +kernel

end Erdos361.Reciprocal.OuterSlack
