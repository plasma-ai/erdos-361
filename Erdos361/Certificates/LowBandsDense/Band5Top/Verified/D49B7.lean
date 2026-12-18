module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 49 and target 7 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 49 7 (List.range' 1 1) = true := by
  decide +kernel

private theorem part1 : check 49 7 (List.range' 2 1) = true := by
  decide +kernel

private theorem part2 : check 49 7 (List.range' 3 1) = true := by
  decide +kernel

private theorem part3 : check 49 7 (List.range' 4 1) = true := by
  decide +kernel

private theorem part4 : check 49 7 (List.range' 5 3) = true := by
  decide +kernel

private theorem part5 : check 49 7 (List.range' 8 3) = true := by
  decide +kernel

private theorem part6 : check 49 7 (List.range' 11 5) = true := by
  decide +kernel

private theorem part7 : check 49 7 (List.range' 16 10) = true := by
  decide +kernel

private theorem part8 : check 49 7 (List.range' 26 23) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check49_7 : check 49 7 (List.range' 1 48) = true := by
  have h1 := check_range_append part0 part1
  have h2 := check_range_append h1 part2
  have h3 := check_range_append h2 part3
  have h4 := check_range_append h3 part4
  have h5 := check_range_append h4 part5
  have h6 := check_range_append h5 part6
  have h7 := check_range_append h6 part7
  simpa only [Nat.reduceAdd] using check_range_append h7 part8

end Erdos361.Certificates.LowBandsDense.Band5Top
