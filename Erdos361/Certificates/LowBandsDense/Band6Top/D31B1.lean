module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D31B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D31B1.T1

/-! # Band-six top supports, order 31, target 1, joined from 2 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node31_1_n0 :
    Kernel.Passes 31 1 6 true 9 112 1 56
      (Kernel.tsupports 31 1 6 true false 31 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 30)
    (L := [[2], [3], [4], [5], [6], [7], [9], [10], [11], [12], [13], [14], [15], [17], [18]] ++ ([[19], [20], [22], [23], [24], [27], [28], [29], [30]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece31_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece31_1_t1) <|
      Kernel.passes_tsupports_nil)

/-- Order 31 and target 1 pass the check with some certificates. -/
theorem check31_1 :
    ∃ certs, Kernel.check 31 1 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node31_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
