module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D32B8.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D32B8.T1

/-! # Band-six top supports, order 32, target 8, joined from 2 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node32_8_n0 :
    Kernel.Passes 32 8 6 true 9 112 1 56
      (Kernel.tsupports 32 8 6 true false 32 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 31)
    (L := [[1], [3], [5], [6], [7], [9], [11], [13], [14], [15]] ++ ([[16], [17], [19], [21], [22], [23], [25], [27], [29], [30], [31]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece32_8_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece32_8_t1) <|
      Kernel.passes_tsupports_nil)

/-- Order 32 and target 8 pass the check with some certificates. -/
theorem check32_8 :
    ∃ certs, Kernel.check 32 8 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node32_8_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
