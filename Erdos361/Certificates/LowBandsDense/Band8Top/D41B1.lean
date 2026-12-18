module

public import Erdos361.Certificates.LowBandsDense.Slices
public import Erdos361.Certificates.LowBandsDense.Band8Top.D41B1.Part0
public import Erdos361.Certificates.LowBandsDense.Band8Top.D41B1.Part1
public import Erdos361.Certificates.LowBandsDense.Band8Top.D41B1.Part2

/-! # Band-eight top supports, order 41, target 1, joined from 3 slices (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Top

/-- The branch certificates of order 41 and target 1. -/
def certs41_1 : List (List Branch) :=
  certs41_1_p0 ++ (certs41_1_p1 ++ (certs41_1_p2 ++ []))

/-- The certificates of order 41 and target 1 pass the check. -/
theorem check41_1 : Kernel.check 41 1 8 true 11 180 1 90 certs41_1 = true :=
  Kernel.check_of_slices <|
    Kernel.checkAll_drop_of_slice slice41_1_p0 <|
    Kernel.checkAll_drop_of_slice slice41_1_p1 <|
    Kernel.checkAll_drop_of_slice slice41_1_p2 <|
    Kernel.checkAll_drop_length (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band8Top
