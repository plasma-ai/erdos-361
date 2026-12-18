module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D32B8.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D32B8.Part1
public import Erdos361.Certificates.LowBandsDense.Band7Top.D32B8.Part2

/-! # Band-seven top supports, order 32, target 8, joined from 3 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 32 and target 8. -/
def certs32_8 : List (List Branch) :=
  certs32_8_p0 ++ (certs32_8_p1 ++ (certs32_8_p2 ++ []))

/-- The certificates of order 32 and target 8 pass the check. -/
theorem check32_8 : Kernel.check 32 8 7 true 5 72 1 72 certs32_8 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice32_8_p0 <|
    Kernel.checkAll_drop_of_slice slice32_8_p1 <|
    Kernel.checkAll_drop_of_slice slice32_8_p2 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
