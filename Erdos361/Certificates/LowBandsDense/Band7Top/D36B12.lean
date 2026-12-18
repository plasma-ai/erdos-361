module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D36B12.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D36B12.Part1

/-! # Band-seven top supports, order 36, target 12, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 36 and target 12. -/
def certs36_12 : List (List Branch) :=
  certs36_12_p0 ++ (certs36_12_p1 ++ [])

/-- The certificates of order 36 and target 12 pass the check. -/
theorem check36_12 : Kernel.check 36 12 7 true 5 72 1 72 certs36_12 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice36_12_p0 <|
    Kernel.checkAll_drop_of_slice slice36_12_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
