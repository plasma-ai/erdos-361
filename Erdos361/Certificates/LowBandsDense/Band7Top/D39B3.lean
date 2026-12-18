module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3.Part2
public import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3.Part3

/-! # Band-seven top supports, order 39, target 3, joined from 4 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 39 and target 3. -/
def certs39_3 : List (List Branch) :=
  certs39_3_p0 ++ (certs39_3_p1 ++ (certs39_3_p2 ++ (certs39_3_p3 ++ [])))

/-- The certificates of order 39 and target 3 pass the check. -/
theorem check39_3 : Kernel.check 39 3 7 true 5 72 1 72 certs39_3 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice39_3_p0 <|
    Kernel.checkAll_drop_of_slice slice39_3_p1 <|
    Kernel.checkAll_drop_of_slice slice39_3_p2 <|
    Kernel.checkAll_drop_of_slice slice39_3_p3 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
