module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L3C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L3C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C4
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C5
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C6
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C7
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L4C8
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C4
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C5
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C6
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C7
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C8
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C9
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C10
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C11
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C12
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C13
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C14
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C15
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C16
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C17
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C18
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C19
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C20
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C21
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C22
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C23
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C24
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C25
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C26
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C27
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C28
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C29
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C30
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C31
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C32
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C33
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C34
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C35
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C36
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C37
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C38
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1.L5C39

/-! # Band-seven shifted supports, order 29, target 1, joined from 6 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1. -/
def certs29_1 : List (List Branch) :=
  certs29_1_l0 ++ (certs29_1_l1 ++ (certs29_1_l2 ++ ((certs29_1_l3c0 ++ (certs29_1_l3c1 ++ [])) ++ ((certs29_1_l4c0 ++ (certs29_1_l4c1 ++ (certs29_1_l4c2 ++ (certs29_1_l4c3 ++ (certs29_1_l4c4 ++ (certs29_1_l4c5 ++ (certs29_1_l4c6 ++ (certs29_1_l4c7 ++ (certs29_1_l4c8 ++ []))))))))) ++ ((certs29_1_l5c0 ++ (certs29_1_l5c1 ++ (certs29_1_l5c2 ++ (certs29_1_l5c3 ++ (certs29_1_l5c4 ++ (certs29_1_l5c5 ++ (certs29_1_l5c6 ++ (certs29_1_l5c7 ++ (certs29_1_l5c8 ++ (certs29_1_l5c9 ++ (certs29_1_l5c10 ++ (certs29_1_l5c11 ++ (certs29_1_l5c12 ++ (certs29_1_l5c13 ++ (certs29_1_l5c14 ++ (certs29_1_l5c15 ++ (certs29_1_l5c16 ++ (certs29_1_l5c17 ++ (certs29_1_l5c18 ++ (certs29_1_l5c19 ++ (certs29_1_l5c20 ++ (certs29_1_l5c21 ++ (certs29_1_l5c22 ++ (certs29_1_l5c23 ++ (certs29_1_l5c24 ++ (certs29_1_l5c25 ++ (certs29_1_l5c26 ++ (certs29_1_l5c27 ++ (certs29_1_l5c28 ++ (certs29_1_l5c29 ++ (certs29_1_l5c30 ++ (certs29_1_l5c31 ++ (certs29_1_l5c32 ++ (certs29_1_l5c33 ++ (certs29_1_l5c34 ++ (certs29_1_l5c35 ++ (certs29_1_l5c36 ++ (certs29_1_l5c37 ++ (certs29_1_l5c38 ++ (certs29_1_l5c39 ++ [])))))))))))))))))))))))))))))))))))))))) ++ [])))))

/-- The certificates of order 29 and target 1 pass the check. -/
theorem check29_1 : Kernel.check 29 1 5 false 5 72 1 72 certs29_1 = true :=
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
    Kernel.checkAll_supports_succ (j := 5) (fuel := 23)
      (Kernel.checkAll_level_of_parents (j := 4) <|
        Kernel.checkAll_parents_slice (j := 4) (s := 0) (n := 282) group29_1_l5c0 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 282) (n := 347) group29_1_l5c1 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 629) (n := 322) group29_1_l5c2 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 951) (n := 358) group29_1_l5c3 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 1309) (n := 404) group29_1_l5c4 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 1713) (n := 468) group29_1_l5c5 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 2181) (n := 676) group29_1_l5c6 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 2857) (n := 374) group29_1_l5c7 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3231) (n := 323) group29_1_l5c8 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3554) (n := 361) group29_1_l5c9 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3915) (n := 406) group29_1_l5c10 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 4321) (n := 467) group29_1_l5c11 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 4788) (n := 690) group29_1_l5c12 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 5478) (n := 360) group29_1_l5c13 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 5838) (n := 349) group29_1_l5c14 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 6187) (n := 407) group29_1_l5c15 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 6594) (n := 463) group29_1_l5c16 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 7057) (n := 645) group29_1_l5c17 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 7702) (n := 425) group29_1_l5c18 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 8127) (n := 403) group29_1_l5c19 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 8530) (n := 425) group29_1_l5c20 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 8955) (n := 557) group29_1_l5c21 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 9512) (n := 574) group29_1_l5c22 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 10086) (n := 404) group29_1_l5c23 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 10490) (n := 470) group29_1_l5c24 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 10960) (n := 685) group29_1_l5c25 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 11645) (n := 410) group29_1_l5c26 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 12055) (n := 472) group29_1_l5c27 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 12527) (n := 680) group29_1_l5c28 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 13207) (n := 467) group29_1_l5c29 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 13674) (n := 563) group29_1_l5c30 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 14237) (n := 595) group29_1_l5c31 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 14832) (n := 597) group29_1_l5c32 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 15429) (n := 612) group29_1_l5c33 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 16041) (n := 695) group29_1_l5c34 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 16736) (n := 696) group29_1_l5c35 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 17432) (n := 703) group29_1_l5c36 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 18135) (n := 766) group29_1_l5c37 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 18901) (n := 975) group29_1_l5c38 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 19876) (n := 599) group29_1_l5c39 <|
        Kernel.checkAll_parents_length (j := 4) (N := 20475) (by decide +kernel)) <|
    Kernel.checkAll_supports_past (j := 5) (fuel := 23) (by decide)

end Erdos361.Certificates.LowBandsDense.Band7Shifted
