module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D26B2

/-! # Strict packing bounds for band-six shifted supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_23_1 :
    ∃ certs, Kernel.check 23 1 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check23_1 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_24_12 :
    ∃ certs, Kernel.check 24 12 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check24_12 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_25_5 :
    ∃ certs, Kernel.check 25 5 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check25_5 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_shifted_26_2 :
    ∃ certs, Kernel.check 26 2 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check26_2 1000000 56000001

end Erdos361.Reciprocal
