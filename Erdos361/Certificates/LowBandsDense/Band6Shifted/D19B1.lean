module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D19B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D19B1.T1

/-! # Band-six shifted supports, order 19, target 1, joined from 2 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[]` pass. -/
theorem node19_1_n0 :
    Kernel.Passes 19 1 4 false 9 112 1 56
      (Kernel.tsupports 19 1 4 false true 19 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 18)
    (L := [[1], [2], [3], [4], [5], [6]] ++ ([[7], [8], [9], [10], [11], [12], [13], [14], [15], [16], [17], [18]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece19_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece19_1_t1) <|
      Kernel.passes_tsupports_nil)

/-- Order 19 and target 1 pass the check with some certificates. -/
theorem check19_1 :
    ∃ certs, Kernel.check 19 1 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node19_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
