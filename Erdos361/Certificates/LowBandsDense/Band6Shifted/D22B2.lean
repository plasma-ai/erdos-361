module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D22B2.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D22B2.T1
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D22B2.T2

/-! # Band-six shifted supports, order 22, target 2, joined from 3 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[]` pass. -/
theorem node22_2_n0 :
    Kernel.Passes 22 2 4 false 9 112 1 56
      (Kernel.tsupports 22 2 4 false true 22 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 21)
    (L := [[1], [2], [3]] ++ ([[4], [5], [6], [7], [8]] ++ ([[9], [10], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21]] ++ [])))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece22_2_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece22_2_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece22_2_t2) <|
      Kernel.passes_tsupports_nil)

/-- Order 22 and target 2 pass the check with some certificates. -/
theorem check22_2 :
    ∃ certs, Kernel.check 22 2 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node22_2_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
