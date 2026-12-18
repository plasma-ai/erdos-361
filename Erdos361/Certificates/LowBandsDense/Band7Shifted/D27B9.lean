module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L3C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L3C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C4
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L4C5
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C0
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C1
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C2
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C3
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C4
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C5
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C6
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C7
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C8
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C9
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C10
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C11
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C12
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C13
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C14
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C15
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C16
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C17
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C18
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C19
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C20
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C21
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C22
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C23
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C24
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C25
public import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9.L5C26

/-! # Band-seven shifted supports, order 27, target 9, joined from 6 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9. -/
def certs27_9 : List (List Branch) :=
  certs27_9_l0 ++ (certs27_9_l1 ++ (certs27_9_l2 ++ ((certs27_9_l3c0 ++ (certs27_9_l3c1 ++ [])) ++ ((certs27_9_l4c0 ++ (certs27_9_l4c1 ++ (certs27_9_l4c2 ++ (certs27_9_l4c3 ++ (certs27_9_l4c4 ++ (certs27_9_l4c5 ++ [])))))) ++ ((certs27_9_l5c0 ++ (certs27_9_l5c1 ++ (certs27_9_l5c2 ++ (certs27_9_l5c3 ++ (certs27_9_l5c4 ++ (certs27_9_l5c5 ++ (certs27_9_l5c6 ++ (certs27_9_l5c7 ++ (certs27_9_l5c8 ++ (certs27_9_l5c9 ++ (certs27_9_l5c10 ++ (certs27_9_l5c11 ++ (certs27_9_l5c12 ++ (certs27_9_l5c13 ++ (certs27_9_l5c14 ++ (certs27_9_l5c15 ++ (certs27_9_l5c16 ++ (certs27_9_l5c17 ++ (certs27_9_l5c18 ++ (certs27_9_l5c19 ++ (certs27_9_l5c20 ++ (certs27_9_l5c21 ++ (certs27_9_l5c22 ++ (certs27_9_l5c23 ++ (certs27_9_l5c24 ++ (certs27_9_l5c25 ++ (certs27_9_l5c26 ++ []))))))))))))))))))))))))))) ++ [])))))

/-- The certificates of order 27 and target 9 pass the check. -/
theorem check27_9 : Kernel.check 27 9 5 false 5 72 1 72 certs27_9 = true :=
  Kernel.check_of_levels <|
    Kernel.checkAll_supports_succ (j := 0) (fuel := 26) group27_9_l0 <|
    Kernel.checkAll_supports_succ (j := 1) (fuel := 25) group27_9_l1 <|
    Kernel.checkAll_supports_succ (j := 2) (fuel := 24) group27_9_l2 <|
    Kernel.checkAll_supports_succ (j := 3) (fuel := 23)
      (Kernel.checkAll_level_of_parents (j := 2) <|
        Kernel.checkAll_parents_slice (j := 2) (s := 0) (n := 282) group27_9_l3c0 <|
        Kernel.checkAll_parents_slice (j := 2) (s := 282) (n := 43) group27_9_l3c1 <|
        Kernel.checkAll_parents_length (j := 2) (N := 325) (by decide +kernel)) <|
    Kernel.checkAll_supports_succ (j := 4) (fuel := 22)
      (Kernel.checkAll_level_of_parents (j := 3) <|
        Kernel.checkAll_parents_slice (j := 3) (s := 0) (n := 312) group27_9_l4c0 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 312) (n := 329) group27_9_l4c1 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 641) (n := 366) group27_9_l4c2 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1007) (n := 408) group27_9_l4c3 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1415) (n := 467) group27_9_l4c4 <|
        Kernel.checkAll_parents_slice (j := 3) (s := 1882) (n := 718) group27_9_l4c5 <|
        Kernel.checkAll_parents_length (j := 3) (N := 2600) (by decide +kernel)) <|
    Kernel.checkAll_supports_succ (j := 5) (fuel := 21)
      (Kernel.checkAll_level_of_parents (j := 4) <|
        Kernel.checkAll_parents_slice (j := 4) (s := 0) (n := 320) group27_9_l5c0 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 320) (n := 350) group27_9_l5c1 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 670) (n := 403) group27_9_l5c2 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 1073) (n := 467) group27_9_l5c3 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 1540) (n := 651) group27_9_l5c4 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 2191) (n := 417) group27_9_l5c5 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 2608) (n := 406) group27_9_l5c6 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3014) (n := 421) group27_9_l5c7 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3435) (n := 564) group27_9_l5c8 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 3999) (n := 567) group27_9_l5c9 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 4566) (n := 409) group27_9_l5c10 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 4975) (n := 471) group27_9_l5c11 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 5446) (n := 680) group27_9_l5c12 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 6126) (n := 409) group27_9_l5c13 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 6535) (n := 481) group27_9_l5c14 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 7016) (n := 676) group27_9_l5c15 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 7692) (n := 463) group27_9_l5c16 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 8155) (n := 591) group27_9_l5c17 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 8746) (n := 574) group27_9_l5c18 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 9320) (n := 612) group27_9_l5c19 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 9932) (n := 597) group27_9_l5c20 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 10529) (n := 693) group27_9_l5c21 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 11222) (n := 699) group27_9_l5c22 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 11921) (n := 709) group27_9_l5c23 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 12630) (n := 775) group27_9_l5c24 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 13405) (n := 996) group27_9_l5c25 <|
        Kernel.checkAll_parents_slice (j := 4) (s := 14401) (n := 549) group27_9_l5c26 <|
        Kernel.checkAll_parents_length (j := 4) (N := 14950) (by decide +kernel)) <|
    Kernel.checkAll_supports_past (j := 5) (fuel := 21) (by decide)

end Erdos361.Certificates.LowBandsDense.Band7Shifted
