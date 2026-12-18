module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Top.D32B4
import all Erdos361.Certificates.LowBandsDense.Band6Top.D32B8
import all Erdos361.Certificates.LowBandsDense.Band6Top.D32B16
import all Erdos361.Certificates.LowBandsDense.Band6Top.D33B3
import all Erdos361.Certificates.LowBandsDense.Band6Top.D34B2
import all Erdos361.Certificates.LowBandsDense.Band6Top.D36B12

/-! # Strict packing bounds for band-six top supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_32_4 :
    ∃ certs, Kernel.check 32 4 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check32_4 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_32_8 :
    ∃ certs, Kernel.check 32 8 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check32_8 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_32_16 :
    ∃ certs, Kernel.check 32 16 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check32_16 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_33_3 :
    ∃ certs, Kernel.check 33 3 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check33_3 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_34_2 :
    ∃ certs, Kernel.check 34 2 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check34_2 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_36_12 :
    ∃ certs, Kernel.check 36 12 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check36_12 1000000 56000001

end Erdos361.Reciprocal
