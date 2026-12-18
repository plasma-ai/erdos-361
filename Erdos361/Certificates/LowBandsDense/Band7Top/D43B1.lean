module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part3
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part4
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part5
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part6
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part7
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part8
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part9
public import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1.Part10

/-! # Band-seven top supports, order 43, target 1, joined from 11 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 43 and target 1. -/
def certs43_1 : List (List Branch) :=
  certs43_1_p0 ++ (certs43_1_p1 ++ (certs43_1_p2 ++ (certs43_1_p3 ++ (certs43_1_p4 ++ (certs43_1_p5 ++ (certs43_1_p6 ++ (certs43_1_p7 ++ (certs43_1_p8 ++ (certs43_1_p9 ++ (certs43_1_p10 ++ []))))))))))

/-- The certificates of order 43 and target 1 pass the check. -/
theorem check43_1 : Kernel.check 43 1 7 true 5 72 1 72 certs43_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice43_1_p0 <|
    Kernel.checkAll_drop_of_slice slice43_1_p1 <|
    Kernel.checkAll_drop_of_slice slice43_1_p2 <|
    Kernel.checkAll_drop_of_slice slice43_1_p3 <|
    Kernel.checkAll_drop_of_slice slice43_1_p4 <|
    Kernel.checkAll_drop_of_slice slice43_1_p5 <|
    Kernel.checkAll_drop_of_slice slice43_1_p6 <|
    Kernel.checkAll_drop_of_slice slice43_1_p7 <|
    Kernel.checkAll_drop_of_slice slice43_1_p8 <|
    Kernel.checkAll_drop_of_slice slice43_1_p9 <|
    Kernel.checkAll_drop_of_slice slice43_1_p10 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
