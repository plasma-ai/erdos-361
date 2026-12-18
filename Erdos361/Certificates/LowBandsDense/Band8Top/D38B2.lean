module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Top.D38B2.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Top.D38B2.Part1

/-! # Band-eight top supports, order 38, target 2, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Top

/-- The branch certificates of order 38 and target 2. -/
def certs38_2 : List (List Branch) :=
  certs38_2_p0 ++ (certs38_2_p1 ++ [])

/-- The certificates of order 38 and target 2 pass the check. -/
theorem check38_2 : Kernel.check 38 2 8 true 11 180 1 90 certs38_2 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice38_2_p0 <|
    Kernel.checkAll_drop_of_slice slice38_2_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Top
