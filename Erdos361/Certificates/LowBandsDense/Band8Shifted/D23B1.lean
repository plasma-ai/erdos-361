module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D23B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D23B1.Part1

/-! # Band-eight shifted supports, order 23, target 1, joined from 2 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 23 and target 1. -/
def certs23_1 : List (List Branch) :=
  certs23_1_p0 ++ (certs23_1_p1 ++ [])

/-- The certificates of order 23 and target 1 pass the check. -/
theorem check23_1 : Kernel.check 23 1 6 false 11 180 1 90 certs23_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice23_1_p0 <|
    Kernel.checkAll_drop_of_slice slice23_1_p1 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Shifted
