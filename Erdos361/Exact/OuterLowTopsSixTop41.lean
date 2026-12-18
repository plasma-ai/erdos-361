module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Top.D41B1
import all Erdos361.Certificates.LowBandsDense.Band6Top.D43B1

/-! # Strict packing bounds for band-six top supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_41_1 :
    ∃ certs, Kernel.check 41 1 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check41_1 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_43_1 :
    ∃ certs, Kernel.check 43 1 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check43_1 1000000 56000001

end Erdos361.Reciprocal
