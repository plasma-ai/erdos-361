module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 47 and target 1 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 47 1 (List.range' 1 3) = true := by
  decide +kernel

private theorem part1 : check 47 1 (List.range' 4 3) = true := by
  decide +kernel

private theorem part2 : check 47 1 (List.range' 7 3) = true := by
  decide +kernel

private theorem part3 : check 47 1 (List.range' 10 8) = true := by
  decide +kernel

private theorem part4 : check 47 1 (List.range' 18 29) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check47_1 : check 47 1 (List.range' 1 46) = true := by
  have h1 := check_range_append part0 part1
  have h2 := check_range_append h1 part2
  have h3 := check_range_append h2 part3
  simpa only [Nat.reduceAdd] using check_range_append h3 part4

end Erdos361.Certificates.LowBandsDense.Band5Top
