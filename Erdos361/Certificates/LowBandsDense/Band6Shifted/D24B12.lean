module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12.T1
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12.T2
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12.T3
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12.T4

/-! # Band-six shifted supports, order 24, target 12, joined from 5 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[]` pass. -/
theorem node24_12_n0 :
    Kernel.Passes 24 12 4 false 9 112 1 56
      (Kernel.tsupports 24 12 4 false true 24 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 23)
    (L := [[1]] ++ ([[2], [3]] ++ ([[4], [5], [6]] ++ ([[7], [8], [9]] ++ ([[10], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21], [22], [23]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece24_12_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece24_12_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece24_12_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece24_12_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece24_12_t4) <|
      Kernel.passes_tsupports_nil)

/-- Order 24 and target 12 pass the check with some certificates. -/
theorem check24_12 :
    ∃ certs, Kernel.check 24 12 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node24_12_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
