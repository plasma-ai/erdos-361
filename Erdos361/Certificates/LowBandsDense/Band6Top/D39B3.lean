module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D39B3.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D39B3.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D39B3.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D39B3.T3

/-! # Band-six top supports, order 39, target 3, joined from 4 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node39_3_n0 :
    Kernel.Passes 39 3 6 true 9 112 1 56
      (Kernel.tsupports 39 3 6 true false 39 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 38)
    (L := [[2], [4]] ++ ([[5], [6], [8]] ++ ([[9], [10], [11], [12], [13]] ++ ([[15], [16], [17], [18], [19], [22], [23], [25], [26], [28], [29], [31], [32], [34], [35], [36], [37], [38]] ++ []))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece39_3_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece39_3_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece39_3_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece39_3_t3) <|
      Kernel.passes_tsupports_nil)

/-- Order 39 and target 3 pass the check with some certificates. -/
theorem check39_3 :
    ∃ certs, Kernel.check 39 3 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node39_3_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
