module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L4C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L4C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L4C2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L4C3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5.L4C4

/-! # Band-seven shifted supports, order 25, target 5, joined from 5 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 25 and target 5. -/
def certs25_5 : List (List Branch) :=
  certs25_5_l0 ++ (certs25_5_l1 ++ (certs25_5_l2 ++ (certs25_5_l3 ++ ((certs25_5_l4c0 ++ (certs25_5_l4c1 ++ (certs25_5_l4c2 ++ (certs25_5_l4c3 ++ (certs25_5_l4c4 ++ []))))) ++ []))))

/-- The certificates of order 25 and target 5 pass the check. -/
theorem check25_5 : Kernel.check 25 5 5 false 5 72 1 72 certs25_5 = true :=
  Kernel.check_of_levels <|
    Kernel.checkAll_supports_succ (j := 0) (fuel := 24) group25_5_l0 <|
    Kernel.checkAll_supports_succ (j := 1) (fuel := 23) group25_5_l1 <|
    Kernel.checkAll_supports_succ (j := 2) (fuel := 22) group25_5_l2 <|
    Kernel.checkAll_supports_succ (j := 3) (fuel := 21) group25_5_l3 <|
    Kernel.checkAll_supports_succ (j := 4) (fuel := 20)
      (Kernel.checkAll_level_of_parents (j := 3) <|
        Kernel.checkAll_parents_slice (j := 3) (s := 0) (n := 331) group25_5_l4c0 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 331) (n := 401) group25_5_l4c1 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 732) (n := 438) group25_5_l4c2 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1170) (n := 580) group25_5_l4c3 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1750) (n := 274) group25_5_l4c4 <|
        Kernel.checkAll_parents_length (j := 3) (N := 2024) (by decide +kernel)) <|
    Kernel.checkAll_supports_past (j := 4) (fuel := 20) (by decide)

end Erdos361.Certificates.LowBandsDense.Band7Shifted
