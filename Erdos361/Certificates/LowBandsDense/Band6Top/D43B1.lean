module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T3
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T4
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T5
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T6
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T7
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T8
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T9
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T10
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T11
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T12
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T13
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T14
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T15
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T16
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T17
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T18
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T19
public import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1.T20

/-! # Band-six top supports, order 43, target 1, joined from 21 pieces and 6 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[2]` pass. -/
theorem node43_1_n5 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 42 [[2]]) :=
  Kernel.passes_tsupports_children (fuel := 41)
    (L := [[2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 12]] ++ ([[2, 13], [2, 15], [2, 16], [2, 23], [2, 24], [2, 25], [2, 28], [2, 30], [2, 31], [2, 33], [2, 35], [2, 37], [2, 39], [2, 41]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t1) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[3]` pass. -/
theorem node43_1_n4 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 42 [[3]]) :=
  Kernel.passes_tsupports_children (fuel := 41)
    (L := [[3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10], [3, 12]] ++ ([[3, 13], [3, 14], [3, 15], [3, 17], [3, 18], [3, 20], [3, 23], [3, 24], [3, 25], [3, 30], [3, 33], [3, 37], [3, 40]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t3) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[5]` pass. -/
theorem node43_1_n3 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 42 [[5]]) :=
  Kernel.passes_tsupports_children (fuel := 41)
    (L := [[5, 6], [5, 7], [5, 8], [5, 9], [5, 10], [5, 14], [5, 15]] ++ ([[5, 16], [5, 18], [5, 20], [5, 21], [5, 23], [5, 27], [5, 28], [5, 31], [5, 32], [5, 33], [5, 35], [5, 37], [5, 38]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t5) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t6) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[7]` pass. -/
theorem node43_1_n2 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 42 [[7]]) :=
  Kernel.passes_tsupports_children (fuel := 41)
    (L := [[7, 12], [7, 13], [7, 14], [7, 17], [7, 18], [7, 19]] ++ ([[7, 21], [7, 24], [7, 25], [7, 27], [7, 28], [7, 31], [7, 32], [7, 34], [7, 35], [7, 38], [7, 39], [7, 42]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t8) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t9) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[8]` pass. -/
theorem node43_1_n1 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 42 [[8]]) :=
  Kernel.passes_tsupports_children (fuel := 41)
    (L := [[8, 13], [8, 15], [8, 16], [8, 17], [8, 19], [8, 23]] ++ ([[8, 24], [8, 25], [8, 27], [8, 30], [8, 31], [8, 32], [8, 34], [8, 35], [8, 37], [8, 39], [8, 40], [8, 41], [8, 42]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t10) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t11) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node43_1_n0 :
    Kernel.Passes 43 1 6 true 9 112 1 56
      (Kernel.tsupports 43 1 6 true false 43 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 42)
    (L := [[2]] ++ ([[3]] ++ ([[4]] ++ ([[5]] ++ ([[6]] ++ ([[7]] ++ ([[8]] ++ ([[9]] ++ ([[10]] ++ ([[12]] ++ ([[13]] ++ ([[14], [15]] ++ ([[16], [17]] ++ ([[18], [19]] ++ ([[20], [21], [23], [24], [25], [27]] ++ ([[28], [30], [31], [32], [33], [34], [35], [37], [38], [39], [40], [41], [42]] ++ []))))))))))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node43_1_n5 <|
     Kernel.passes_tsupports_append node43_1_n4 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t4) <|
     Kernel.passes_tsupports_append node43_1_n3 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t7) <|
     Kernel.passes_tsupports_append node43_1_n2 <|
     Kernel.passes_tsupports_append node43_1_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t12) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t13) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t14) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t15) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t16) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t17) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t18) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t19) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece43_1_t20) <|
      Kernel.passes_tsupports_nil)

/-- Order 43 and target 1 pass the check with some certificates. -/
theorem check43_1 :
    ∃ certs, Kernel.check 43 1 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node43_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
