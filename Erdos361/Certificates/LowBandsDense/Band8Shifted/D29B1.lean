module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L3C0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L3C1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C3
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C4
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C5
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C6
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C7
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1.L4C8

/-! # Band-eight shifted supports, order 29, target 1, joined from 5 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 29 and target 1. -/
def certs29_1 : List (List Branch) :=
  certs29_1_l0 ++ (certs29_1_l1 ++ (certs29_1_l2 ++ ((certs29_1_l3c0 ++ (certs29_1_l3c1 ++ [])) ++ ((certs29_1_l4c0 ++ (certs29_1_l4c1 ++ (certs29_1_l4c2 ++ (certs29_1_l4c3 ++ (certs29_1_l4c4 ++ (certs29_1_l4c5 ++ (certs29_1_l4c6 ++ (certs29_1_l4c7 ++ (certs29_1_l4c8 ++ []))))))))) ++ []))))

/-- The certificates of order 29 and target 1 pass the check. -/
theorem check29_1 : Kernel.check 29 1 6 false 11 180 1 90 certs29_1 = true :=
  Kernel.check_of_levels <|
    Kernel.checkAll_supports_succ (j := 0) (fuel := 28) group29_1_l0 <|
    Kernel.checkAll_supports_succ (j := 1) (fuel := 27) group29_1_l1 <|
    Kernel.checkAll_supports_succ (j := 2) (fuel := 26) group29_1_l2 <|
    Kernel.checkAll_supports_succ (j := 3) (fuel := 25)
      (Kernel.checkAll_level_of_parents (j := 2) <|
        Kernel.checkAll_parents_slice (j := 2) (s := 0) (n := 227) group29_1_l3c0 <|
        Kernel.checkAll_parents_slice (j := 2) (s := 227) (n := 151) group29_1_l3c1 <|
        Kernel.checkAll_parents_length (j := 2) (N := 378) (by decide +kernel)) <|
    Kernel.checkAll_supports_succ (j := 4) (fuel := 24)
      (Kernel.checkAll_level_of_parents (j := 3) <|
        Kernel.checkAll_parents_slice (j := 3) (s := 0) (n := 248) group29_1_l4c0 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 248) (n := 310) group29_1_l4c1 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 558) (n := 329) group29_1_l4c2 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 887) (n := 372) group29_1_l4c3 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1259) (n := 337) group29_1_l4c4 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1596) (n := 405) group29_1_l4c5 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 2001) (n := 462) group29_1_l4c6 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 2463) (n := 575) group29_1_l4c7 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 3038) (n := 238) group29_1_l4c8 <|
        Kernel.checkAll_parents_length (j := 3) (N := 3276) (by decide +kernel)) <|
    Kernel.checkAll_supports_past (j := 4) (fuel := 24) (by decide)

end Erdos361.Certificates.LowBandsDense.Band8Shifted
