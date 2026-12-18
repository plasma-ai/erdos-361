module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1.T3
public import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1.T4

/-! # Band-six top supports, order 37, target 1, joined from 5 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node37_1_n0 :
    Kernel.Passes 37 1 6 true 9 112 1 56
      (Kernel.tsupports 37 1 6 true false 37 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 36)
    (L := [[2], [3]] ++ ([[4], [5], [6]] ++ ([[7], [8], [9]] ++ ([[10], [11], [12], [13], [14], [16]] ++ ([[17], [18], [20], [21], [22], [23], [24], [26], [27], [29], [30], [32], [33], [34], [35], [36]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece37_1_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece37_1_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece37_1_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece37_1_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece37_1_t4) <|
      Kernel.passes_tsupports_nil)

/-- Order 37 and target 1 pass the check with some certificates. -/
theorem check37_1 :
    ∃ certs, Kernel.check 37 1 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node37_1_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
