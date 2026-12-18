module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part3
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part4
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part5
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part6
public import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1.Part7

/-! # Band-seven top supports, order 41, target 1, joined from 8 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 41 and target 1. -/
def certs41_1 : List (List Branch) :=
  certs41_1_p0 ++ (certs41_1_p1 ++ (certs41_1_p2 ++ (certs41_1_p3 ++ (certs41_1_p4 ++ (certs41_1_p5 ++ (certs41_1_p6 ++ (certs41_1_p7 ++ [])))))))

/-- The certificates of order 41 and target 1 pass the check. -/
theorem check41_1 : Kernel.check 41 1 7 true 5 72 1 72 certs41_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice41_1_p0 <|
    Kernel.checkAll_drop_of_slice slice41_1_p1 <|
    Kernel.checkAll_drop_of_slice slice41_1_p2 <|
    Kernel.checkAll_drop_of_slice slice41_1_p3 <|
    Kernel.checkAll_drop_of_slice slice41_1_p4 <|
    Kernel.checkAll_drop_of_slice slice41_1_p5 <|
    Kernel.checkAll_drop_of_slice slice41_1_p6 <|
    Kernel.checkAll_drop_of_slice slice41_1_p7 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
