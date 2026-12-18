module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D16B4
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D16B8
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D17B1
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D18B6
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D19B1
import all Erdos361.Certificates.LowBandsDense.Band6Shifted.D22B2

/-! # Strict packing bounds for band-six shifted supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_16_4 :
    ∃ certs, Kernel.check 16 4 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check16_4 1000000 56000001

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_16_8 :
    ∃ certs, Kernel.check 16 8 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check16_8 1000000 56000001

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_17_1 :
    ∃ certs, Kernel.check 17 1 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check17_1 1000000 56000001

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_18_6 :
    ∃ certs, Kernel.check 18 6 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check18_6 1000000 56000001

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_19_1 :
    ∃ certs, Kernel.check 19 1 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check19_1 1000000 56000001

set_option maxHeartbeats 12000000 in
theorem outer_low_six_shifted_22_2 :
    ∃ certs, Kernel.check 22 2 4 false 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Shifted.check22_2 1000000 56000001

end Erdos361.Reciprocal
