module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T3
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T4
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T5
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T6
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T7
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T8
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T9
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T10
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T11
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T12
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T13
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T14
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T15
public import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1.T16

/-! # Band-six top supports, order 41, target 1, joined from 17 pieces and 4 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[2]` pass. -/
theorem node41_1_n3 :
    Kernel.Passes 41 1 6 true 9 112 1 56
      (Kernel.tsupports 41 1 6 true false 40 [[2]]) :=
  Kernel.passes_tsupports_children (fuel := 39)
    (L := [[2, 3], [2, 4], [2, 5], [2, 6], [2, 9], [2, 11], [2, 13], [2, 15], [2, 16], [2, 22], [2, 23], [2, 24], [2, 25], [2, 26]] ++ ([[2, 28], [2, 29], [2, 35], [2, 37], [2, 39]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t1) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[3]` pass. -/
theorem node41_1_n2 :
    Kernel.Passes 41 1 6 true 9 112 1 56
      (Kernel.tsupports 41 1 6 true false 40 [[3]]) :=
  Kernel.passes_tsupports_children (fuel := 39)
    (L := [[3, 4], [3, 5], [3, 6], [3, 8], [3, 10], [3, 17], [3, 19], [3, 22], [3, 23], [3, 24], [3, 25], [3, 26], [3, 28]] ++ ([[3, 29], [3, 32], [3, 34], [3, 35], [3, 38]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t3) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[5]` pass. -/
theorem node41_1_n1 :
    Kernel.Passes 41 1 6 true 9 112 1 56
      (Kernel.tsupports 41 1 6 true false 40 [[5]]) :=
  Kernel.passes_tsupports_children (fuel := 39)
    (L := [[5, 6], [5, 10], [5, 12], [5, 13], [5, 15], [5, 18], [5, 19], [5, 20], [5, 23]] ++ ([[5, 24], [5, 25], [5, 28], [5, 29], [5, 30], [5, 35], [5, 36]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t5) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t6) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node41_1_n0 :
    Kernel.Passes 41 1 6 true 9 112 1 56
      (Kernel.tsupports 41 1 6 true false 41 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 40)
    (L := [[2]] ++ ([[3]] ++ ([[4]] ++ ([[5]] ++ ([[6]] ++ ([[8]] ++ ([[9]] ++ ([[10]] ++ ([[11]] ++ ([[12]] ++ ([[13], [15], [16]] ++ ([[17], [18], [19]] ++ ([[20], [22], [23], [24], [25], [26], [27], [28], [29], [30], [32], [34]] ++ ([[35], [36], [37], [38], [39], [40]] ++ []))))))))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node41_1_n3 <|
     Kernel.passes_tsupports_append node41_1_n2 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t4) <|
     Kernel.passes_tsupports_append node41_1_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t7) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t8) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t9) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t10) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t11) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t12) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t13) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t14) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t15) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece41_1_t16) <|
      Kernel.passes_tsupports_nil)

/-- Order 41 and target 1 pass the check with some certificates. -/
theorem check41_1 :
    ∃ certs, Kernel.check 41 1 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node41_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
