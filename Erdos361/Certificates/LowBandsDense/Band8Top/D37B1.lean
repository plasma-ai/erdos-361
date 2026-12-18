module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Top.D37B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Top.D37B1.Part1

/-! # Band-eight top supports, order 37, target 1, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Top

/-- The branch certificates of order 37 and target 1. -/
def certs37_1 : List (List Branch) :=
  certs37_1_p0 ++ (certs37_1_p1 ++ [])

/-- The certificates of order 37 and target 1 pass the check. -/
theorem check37_1 : Kernel.check 37 1 8 true 11 180 1 90 certs37_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice37_1_p0 <|
    Kernel.checkAll_drop_of_slice slice37_1_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Top
