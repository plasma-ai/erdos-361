module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D34B2.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D34B2.T1

/-! # Band-six top supports, order 34, target 2, joined from 2 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node34_2_n0 :
    Kernel.Passes 34 2 6 true 9 112 1 56
      (Kernel.tsupports 34 2 6 true false 34 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 33)
    (L := [[3], [4], [5], [7], [8], [10], [11]] ++ ([[13], [15], [16], [17], [19], [20], [21], [22], [24], [25], [27], [28], [29], [30], [31], [32], [33]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece34_2_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece34_2_t1) <|
      Kernel.passes_tsupports_nil)

/-- Order 34 and target 2 pass the check with some certificates. -/
theorem check34_2 :
    ∃ certs, Kernel.check 34 2 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node34_2_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
