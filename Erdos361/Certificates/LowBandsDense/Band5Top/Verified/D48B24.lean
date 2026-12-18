module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 48 and target 24 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 48 24 (List.range' 1 2) = true := by
  decide +kernel

private theorem part1 : check 48 24 (List.range' 3 2) = true := by
  decide +kernel

private theorem part2 : check 48 24 (List.range' 5 4) = true := by
  decide +kernel

private theorem part3 : check 48 24 (List.range' 9 5) = true := by
  decide +kernel

private theorem part4 : check 48 24 (List.range' 14 17) = true := by
  decide +kernel

private theorem part5 : check 48 24 (List.range' 31 17) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check48_24 : check 48 24 (List.range' 1 47) = true := by
  have h1 := check_range_append part0 part1
  have h2 := check_range_append h1 part2
  have h3 := check_range_append h2 part3
  have h4 := check_range_append h3 part4
  simpa only [Nat.reduceAdd] using check_range_append h4 part5

end Erdos361.Certificates.LowBandsDense.Band5Top
