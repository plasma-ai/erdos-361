module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks

/-! # Marked roots whose seed already reaches the shifted target -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

/-- A hit in the seed's threefold sum mask proves the whole root check. -/
theorem checkPrefix_of_seedHit {d b r : ℕ}
    (h : Kernel.hit (masks d (markedSeed r)).three (Band5ShiftedScan.shiftedTarget d b r) = true) :
    checkPrefix d b r [] = true := by
  apply checkPrefix_root_of_visit
  change Kernel.hit (masks d (markedSeed r)).three (shift d b r).shifted = true at h
  cases rootFuel d r <;> simp only [visit, h, Bool.true_or]

end Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
