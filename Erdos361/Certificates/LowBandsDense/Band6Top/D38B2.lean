module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2.T3
public import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2.T4

/-! # Band-six top supports, order 38, target 2, joined from 5 pieces and 1 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[]` pass. -/
theorem node38_2_n0 :
    Kernel.Passes 38 2 6 true 9 112 1 56
      (Kernel.tsupports 38 2 6 true false 38 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 37)
    (L := [[3], [4]] ++ ([[5], [6]] ++ ([[7], [9], [11], [12], [14]] ++ ([[15], [16], [17], [18], [19], [21], [22], [23], [24], [25], [27], [28], [30], [31]] ++ ([[33], [34], [35], [36], [37]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece38_2_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece38_2_t1) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece38_2_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece38_2_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece38_2_t4) <|
      Kernel.passes_tsupports_nil)

/-- Order 38 and target 2 pass the check with some certificates. -/
theorem check38_2 :
    ∃ certs, Kernel.check 38 2 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node38_2_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
