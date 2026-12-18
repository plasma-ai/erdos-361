module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T1
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T2
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T3
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T4
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T5
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T6
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T7
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T8
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1.T9

/-! # Band-six shifted supports, order 23, target 1, joined from 10 pieces and 2 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[1]` pass. -/
theorem node23_1_n1 :
    Kernel.Passes 23 1 4 false 9 112 1 56
      (Kernel.tsupports 23 1 4 false true 22 [[1]]) :=
  Kernel.passes_tsupports_children (fuel := 21)
    (L := [[1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [1, 11], [1, 12], [1, 13], [1, 14], [1, 15]] ++ ([[1, 16], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 1, 1, []⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨2, 0, 2, [1]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t1) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node23_1_n0 :
    Kernel.Passes 23 1 4 false 9 112 1 56
      (Kernel.tsupports 23 1 4 false true 23 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 22)
    (L := [[1]] ++ ([[2]] ++ ([[3]] ++ ([[4]] ++ ([[5]] ++ ([[6], [7]] ++ ([[8], [9]] ++ ([[10], [11], [12], [13], [14], [15]] ++ ([[16], [17], [18], [19], [20], [21], [22]] ++ [])))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node23_1_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t4) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t5) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t6) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t7) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t8) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece23_1_t9) <|
      Kernel.passes_tsupports_nil)

/-- Order 23 and target 1 pass the check with some certificates. -/
theorem check23_1 :
    ∃ certs, Kernel.check 23 1 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node23_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
