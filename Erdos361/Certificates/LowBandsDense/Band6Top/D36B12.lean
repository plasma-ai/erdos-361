module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D36B12.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D36B12.T1

/-! # Band-six top supports, order 36, target 12, joined from 2 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node36_12_n0 :
    Kernel.Passes 36 12 6 true 9 112 1 56
      (Kernel.tsupports 36 12 6 true false 36 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 35)
    (L := [[1], [5], [7], [9], [10], [11], [13], [15], [17], [18]] ++ ([[19], [22], [23], [25], [27], [29], [31], [33], [34], [35]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece36_12_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece36_12_t1) <|
      Kernel.passes_tsupports_nil)

/-- Order 36 and target 12 pass the check with some certificates. -/
theorem check36_12 :
    ∃ certs, Kernel.check 36 12 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node36_12_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
