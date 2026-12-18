module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T1
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T2
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T3
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T4
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T5
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T6
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T7
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T8
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T9
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T10
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T11
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T12
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T13
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T14
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T15
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T16
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5.T17

/-! # Band-six shifted supports, order 25, target 5, joined from 18 pieces and 6 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[1]` pass. -/
theorem node25_5_n5 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 24 [[1]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7]] ++ ([[1, 8], [1, 9], [1, 10], [1, 11], [1, 12], [1, 13], [1, 14], [1, 15], [1, 16], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21]] ++ ([[1, 22], [1, 23], [1, 24]] ++ [])))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨4, 0, 0, [1, 1, 1, 1, 1]⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨2, 0, 2, [1, 1, 1, 1, 1]⟩, .strict ⟨1, 0, 0, [1, 1]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t2) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[2]` pass. -/
theorem node25_5_n4 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 24 [[2]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[2, 3], [2, 4], [2, 5], [2, 6]] ++ ([[2, 7], [2, 8], [2, 9], [2, 10], [2, 11], [2, 12], [2, 13], [2, 14], [2, 15], [2, 16], [2, 17], [2, 18], [2, 19], [2, 20]] ++ ([[2, 21], [2, 22], [2, 23], [2, 24]] ++ [])))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t4) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t5) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[3]` pass. -/
theorem node25_5_n3 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 24 [[3]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10]] ++ ([[3, 11], [3, 12], [3, 13], [3, 14], [3, 15], [3, 16], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [3, 23], [3, 24]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 10 [(⟨0, 0, 1, []⟩, 8), (⟨2, 0, 2, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨4, 0, 0, [3, 3, 3, 3, 3, 3, 3, 3]⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 10 [(⟨0, 0, 1, []⟩, 8), (⟨2, 0, 2, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t6) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t7) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[4]` pass. -/
theorem node25_5_n2 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 24 [[4]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[4, 5], [4, 6], [4, 7], [4, 8], [4, 9], [4, 10], [4, 11], [4, 12]] ++ ([[4, 13], [4, 14], [4, 15], [4, 16], [4, 17], [4, 18], [4, 19], [4, 20], [4, 21], [4, 22], [4, 23], [4, 24]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t8) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t9) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[5]` pass. -/
theorem node25_5_n1 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 24 [[5]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[5, 6], [5, 7], [5, 8], [5, 9], [5, 10], [5, 11], [5, 12], [5, 13]] ++ ([[5, 14], [5, 15], [5, 16], [5, 17], [5, 18], [5, 19], [5, 20], [5, 21], [5, 22], [5, 23], [5, 24]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t10) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t11) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node25_5_n0 :
    Kernel.Passes 25 5 4 false 9 112 1 56
      (Kernel.tsupports 25 5 4 false true 25 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 24)
    (L := [[1]] ++ ([[2]] ++ ([[3]] ++ ([[4]] ++ ([[5]] ++ ([[6]] ++ ([[7]] ++ ([[8]] ++ ([[9], [10]] ++ ([[11], [12], [13]] ++ ([[14], [15], [16], [17], [18], [19], [20], [21], [22], [23], [24]] ++ [])))))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node25_5_n5 <|
     Kernel.passes_tsupports_append node25_5_n4 <|
     Kernel.passes_tsupports_append node25_5_n3 <|
     Kernel.passes_tsupports_append node25_5_n2 <|
     Kernel.passes_tsupports_append node25_5_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t12) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t13) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t14) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t15) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t16) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece25_5_t17) <|
      Kernel.passes_tsupports_nil)

/-- Order 25 and target 5 pass the check with some certificates. -/
theorem check25_5 :
    ∃ certs, Kernel.check 25 5 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node25_5_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
