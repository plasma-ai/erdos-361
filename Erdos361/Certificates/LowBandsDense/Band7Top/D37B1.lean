module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1.Part2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1.Part3

/-! # Band-seven top supports, order 37, target 1, joined from 4 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 37 and target 1. -/
def certs37_1 : List (List Branch) :=
  certs37_1_p0 ++ (certs37_1_p1 ++ (certs37_1_p2 ++ (certs37_1_p3 ++ [])))

/-- The certificates of order 37 and target 1 pass the check. -/
theorem check37_1 : Kernel.check 37 1 7 true 5 72 1 72 certs37_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice37_1_p0 <|
    Kernel.checkAll_drop_of_slice slice37_1_p1 <|
    Kernel.checkAll_drop_of_slice slice37_1_p2 <|
    Kernel.checkAll_drop_of_slice slice37_1_p3 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
