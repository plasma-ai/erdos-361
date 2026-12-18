module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B3
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9

/-! # Strict packing bounds for band-six shifted supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_27_3 :
    ∃ certs, Kernel.check 27 3 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check27_3 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_27_9 :
    ∃ certs, Kernel.check 27 9 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check27_9 1000000 56000001

end Erdos361.Reciprocal
