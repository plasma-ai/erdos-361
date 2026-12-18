module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D25B5.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D25B5.Part1

/-! # Band-eight shifted supports, order 25, target 5, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 25 and target 5. -/
def certs25_5 : List (List Branch) :=
  certs25_5_p0 ++ (certs25_5_p1 ++ [])

/-- The certificates of order 25 and target 5 pass the check. -/
theorem check25_5 : Kernel.check 25 5 6 false 11 180 1 90 certs25_5 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice25_5_p0 <|
    Kernel.checkAll_drop_of_slice slice25_5_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Shifted
