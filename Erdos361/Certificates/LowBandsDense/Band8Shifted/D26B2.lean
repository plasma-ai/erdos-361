module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L3
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C3
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C4
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2.L4C5

/-! # Band-eight shifted supports, order 26, target 2, joined from 5 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 26 and target 2. -/
def certs26_2 : List (List Branch) :=
  certs26_2_l0 ++ (certs26_2_l1 ++ (certs26_2_l2 ++ (certs26_2_l3 ++ ((certs26_2_l4c0 ++ (certs26_2_l4c1 ++ (certs26_2_l4c2 ++ (certs26_2_l4c3 ++ (certs26_2_l4c4 ++ (certs26_2_l4c5 ++ [])))))) ++ []))))

/-- The certificates of order 26 and target 2 pass the check. -/
theorem check26_2 : Kernel.check 26 2 6 false 11 180 1 90 certs26_2 = true :=
  Kernel.check_of_levels <|
    Kernel.checkAll_supports_succ (j := 0) (fuel := 25) group26_2_l0 <|
    Kernel.checkAll_supports_succ (j := 1) (fuel := 24) group26_2_l1 <|
    Kernel.checkAll_supports_succ (j := 2) (fuel := 23) group26_2_l2 <|
    Kernel.checkAll_supports_succ (j := 3) (fuel := 22) group26_2_l3 <|
    Kernel.checkAll_supports_succ (j := 4) (fuel := 21)
      (Kernel.checkAll_level_of_parents (j := 3) <|
        Kernel.checkAll_parents_slice (j := 3) (s := 0) (n := 320) group26_2_l4c0 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 320) (n := 350) group26_2_l4c1 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 670) (n := 403) group26_2_l4c2 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1073) (n := 467) group26_2_l4c3 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1540) (n := 651) group26_2_l4c4 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 2191) (n := 109) group26_2_l4c5 <|
        Kernel.checkAll_parents_length (j := 3) (N := 2300) (by decide +kernel)) <|
    Kernel.checkAll_supports_past (j := 4) (fuel := 21) (by decide)

end Erdos361.Certificates.LowBandsDense.Band8Shifted
