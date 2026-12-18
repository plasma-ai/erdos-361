module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 46 and target 2 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 46 2 (List.range' 1 4) = true := by
  decide +kernel

private theorem part1 : check 46 2 (List.range' 5 3) = true := by
  decide +kernel

private theorem part2 : check 46 2 (List.range' 8 7) = true := by
  decide +kernel

private theorem part3 : check 46 2 (List.range' 15 31) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check46_2 : check 46 2 (List.range' 1 45) = true := by
  have h1 := check_range_append part0 part1
  have h2 := check_range_append h1 part2
  simpa only [Nat.reduceAdd] using check_range_append h2 part3

end Erdos361.Certificates.LowBandsDense.Band5Top
