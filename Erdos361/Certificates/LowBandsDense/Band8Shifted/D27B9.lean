module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L3C0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L3C1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C0
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C1
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C2
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C3
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C4
public import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9.L4C5

/-! # Band-eight shifted supports, order 27, target 9, joined from 5 levels (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 27 and target 9. -/
def certs27_9 : List (List Branch) :=
  certs27_9_l0 ++ (certs27_9_l1 ++ (certs27_9_l2 ++ ((certs27_9_l3c0 ++ (certs27_9_l3c1 ++ [])) ++ ((certs27_9_l4c0 ++ (certs27_9_l4c1 ++ (certs27_9_l4c2 ++ (certs27_9_l4c3 ++ (certs27_9_l4c4 ++ (certs27_9_l4c5 ++ [])))))) ++ []))))

/-- The certificates of order 27 and target 9 pass the check. -/
theorem check27_9 : Kernel.check 27 9 6 false 11 180 1 90 certs27_9 = true :=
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
    Kernel.checkAll_supports_past (j := 4) (fuel := 22) (by decide)

end Erdos361.Certificates.LowBandsDense.Band8Shifted
