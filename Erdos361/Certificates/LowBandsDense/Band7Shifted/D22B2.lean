module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D22B2.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D22B2.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D22B2.Part2

/-! # Band-seven shifted supports, order 22, target 2, joined from 3 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 22 and target 2. -/
def certs22_2 : List (List Branch) :=
  certs22_2_p0 ++ (certs22_2_p1 ++ (certs22_2_p2 ++ []))

/-- The certificates of order 22 and target 2 pass the check. -/
theorem check22_2 : Kernel.check 22 2 5 false 5 72 1 72 certs22_2 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice22_2_p0 <|
    Kernel.checkAll_drop_of_slice slice22_2_p1 <|
    Kernel.checkAll_drop_of_slice slice22_2_p2 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Shifted
