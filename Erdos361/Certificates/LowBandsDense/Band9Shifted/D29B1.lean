module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D29B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D29B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band9Shifted.D29B1.Part2

/-! # Band-nine shifted supports, order 29, target 1, joined from 3 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band9Shifted

/-- The branch certificates of order 29 and target 1. -/
def certs29_1 : List (List Branch) :=
  certs29_1_p0 ++ (certs29_1_p1 ++ (certs29_1_p2 ++ []))

/-- The certificates of order 29 and target 1 pass the check. -/
theorem check29_1 : Kernel.check 29 1 7 false 3 55 1 110 certs29_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice29_1_p0 <|
    Kernel.checkAll_drop_of_slice slice29_1_p1 <|
    Kernel.checkAll_drop_of_slice slice29_1_p2 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band9Shifted
