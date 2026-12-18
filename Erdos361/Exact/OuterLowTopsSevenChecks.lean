module

public import Erdos361.Exact.OuterLowTopsSlack
public import Erdos361.Certificates.LowBandsDense.Band7Top.D32B8
public import Erdos361.Certificates.LowBandsDense.Band7Top.D32B16
public import Erdos361.Certificates.LowBandsDense.Band7Top.D33B3
public import Erdos361.Certificates.LowBandsDense.Band7Top.D34B2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D36B12
public import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D38B2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D16B8
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D17B1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D18B6
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D19B1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D22B2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D23B1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D26B2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D31B1

/-! # Band-seven packing certificates at the stricter cap -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterSlack

open Certificates.LowBandsDense

set_option maxHeartbeats 12000000

theorem check7Top32_8 :
    recheck 32 5 72 1000000 72000001 Band7Top.certs32_8 = true := by
  decide +kernel

theorem check7Top32_16 :
    recheck 32 5 72 1000000 72000001 Band7Top.certs32_16 = true := by
  decide +kernel

theorem check7Top33_3 :
    recheck 33 5 72 1000000 72000001 Band7Top.certs33_3 = true := by
  decide +kernel

theorem check7Top34_2 :
    recheck 34 5 72 1000000 72000001 Band7Top.certs34_2 = true := by
  decide +kernel

theorem check7Top36_12 :
    recheck 36 5 72 1000000 72000001 Band7Top.certs36_12 = true := by
  decide +kernel

theorem check7Top37_1 :
    recheck 37 5 72 1000000 72000001 Band7Top.certs37_1 = true := by
  decide +kernel

theorem check7Top38_2 :
    recheck 38 5 72 1000000 72000001 Band7Top.certs38_2 = true := by
  decide +kernel

theorem check7Top39_3 :
    recheck 39 5 72 1000000 72000001 Band7Top.certs39_3 = true := by
  decide +kernel

theorem check7Top41_1 :
    recheck 41 5 72 1000000 72000001 Band7Top.certs41_1 = true := by
  decide +kernel

theorem check7Top43_1 :
    recheck 43 5 72 1000000 72000001 Band7Top.certs43_1 = true := by
  decide +kernel

theorem check7Shifted16_8 :
    recheck 16 5 72 1000000 72000001 Band7Shifted.certs16_8 = true := by
  decide +kernel

theorem check7Shifted17_1 :
    recheck 17 5 72 1000000 72000001 Band7Shifted.certs17_1 = true := by
  decide +kernel

theorem check7Shifted18_6 :
    recheck 18 5 72 1000000 72000001 Band7Shifted.certs18_6 = true := by
  decide +kernel

theorem check7Shifted19_1 :
    recheck 19 5 72 1000000 72000001 Band7Shifted.certs19_1 = true := by
  decide +kernel

theorem check7Shifted22_2 :
    recheck 22 5 72 1000000 72000001 Band7Shifted.certs22_2 = true := by
  decide +kernel

theorem check7Shifted23_1 :
    recheck 23 5 72 1000000 72000001 Band7Shifted.certs23_1 = true := by
  decide +kernel

theorem check7Shifted25_5 :
    recheck 25 5 72 1000000 72000001 Band7Shifted.certs25_5 = true := by
  decide +kernel

theorem check7Shifted26_2 :
    recheck 26 5 72 1000000 72000001 Band7Shifted.certs26_2 = true := by
  decide +kernel

theorem check7Shifted27_3 :
    recheck 27 5 72 1000000 72000001 Band7Shifted.certs27_3 = true := by
  decide +kernel

theorem check7Shifted27_9 :
    recheck 27 5 72 1000000 72000001 Band7Shifted.certs27_9 = true := by
  decide +kernel

theorem check7Shifted29_1 :
    recheck 29 5 72 1000000 72000001 Band7Shifted.certs29_1 = true := by
  decide +kernel

theorem check7Shifted31_1 :
    recheck 31 5 72 1000000 72000001 Band7Shifted.certs31_1 = true := by
  decide +kernel

end Erdos361.Reciprocal.OuterSlack
