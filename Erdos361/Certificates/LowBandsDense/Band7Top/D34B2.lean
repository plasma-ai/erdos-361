module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band7Top.D34B2.Part0
public import Erdos361.Certificates.LowBandsDense.Band7Top.D34B2.Part1

/-! # Band-seven top supports, order 34, target 2, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 34 and target 2. -/
def certs34_2 : List (List Branch) :=
  certs34_2_p0 ++ (certs34_2_p1 ++ [])

/-- The certificates of order 34 and target 2 pass the check. -/
theorem check34_2 : Kernel.check 34 2 7 true 5 72 1 72 certs34_2 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice34_2_p0 <|
    Kernel.checkAll_drop_of_slice slice34_2_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band7Top
