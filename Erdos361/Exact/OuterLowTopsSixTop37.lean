module

public import Erdos361.Exact.OuterLowTopsTree
import all Erdos361.Certificates.LowBandsDense.Band6Top.D37B1
import all Erdos361.Certificates.LowBandsDense.Band6Top.D38B2
import all Erdos361.Certificates.LowBandsDense.Band6Top.D39B3
import all Erdos361.Certificates.LowBandsDense.Band6Top.D40B20

/-! # Strict packing bounds for band-six top supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_37_1 :
    ∃ certs, Kernel.check 37 1 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check37_1 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_38_2 :
    ∃ certs, Kernel.check 38 2 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check38_2 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_39_3 :
    ∃ certs, Kernel.check 39 3 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check39_3 1000000 56000001

set_option maxHeartbeats 40000000 in
theorem outer_low_six_top_40_20 :
    ∃ certs, Kernel.check 40 20 6 true 9 112 1000000 56000001 certs = true := by
  strict_low_tree Band6Top.check40_20 1000000 56000001

end Erdos361.Reciprocal
