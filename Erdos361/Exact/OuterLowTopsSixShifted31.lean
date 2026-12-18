module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D31B1

/-! # Strict packing bounds for band-six shifted supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_31_1 :
    ∃ certs, Kernel.check 31 1 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check31_1 1000000 56000001

end Erdos361.Reciprocal
