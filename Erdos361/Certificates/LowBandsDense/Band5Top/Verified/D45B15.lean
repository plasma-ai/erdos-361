module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 45 and target 15 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 45 15 (List.range' 1 7) = true := by
  decide +kernel

private theorem part1 : check 45 15 (List.range' 8 26) = true := by
  decide +kernel

private theorem part2 : check 45 15 (List.range' 34 11) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check45_15 : check 45 15 (List.range' 1 44) = true := by
  have h1 := check_range_append part0 part1
  simpa only [Nat.reduceAdd] using check_range_append h1 part2

end Erdos361.Certificates.LowBandsDense.Band5Top
