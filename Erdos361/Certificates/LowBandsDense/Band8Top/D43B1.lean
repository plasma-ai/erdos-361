module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1.Part2
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1.Part3
public import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1.Part4

/-! # Band-eight top supports, order 43, target 1, joined from 5 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Top

/-- The branch certificates of order 43 and target 1. -/
def certs43_1 : List (List Branch) :=
  certs43_1_p0 ++ (certs43_1_p1 ++ (certs43_1_p2 ++ (certs43_1_p3 ++ (certs43_1_p4 ++ []))))

/-- The certificates of order 43 and target 1 pass the check. -/
theorem check43_1 : Kernel.check 43 1 8 true 11 180 1 90 certs43_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice43_1_p0 <|
    Kernel.checkAll_drop_of_slice slice43_1_p1 <|
    Kernel.checkAll_drop_of_slice slice43_1_p2 <|
    Kernel.checkAll_drop_of_slice slice43_1_p3 <|
    Kernel.checkAll_drop_of_slice slice43_1_p4 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Top
