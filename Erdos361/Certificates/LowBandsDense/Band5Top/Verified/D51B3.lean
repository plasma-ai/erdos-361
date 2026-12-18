module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker

/-! # Band-five top supports at order 51 and target 3 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Consecutive ranges of first labels limit the memory of each kernel check.
private theorem part0 : check 51 3 (List.range' 1 3) = true := by
  decide +kernel

private theorem part1 : check 51 3 (List.range' 4 1) = true := by
  decide +kernel

private theorem part2 : check 51 3 (List.range' 5 1) = true := by
  decide +kernel

private theorem part3 : check 51 3 (List.range' 6 2) = true := by
  decide +kernel

private theorem part4 : check 51 3 (List.range' 8 1) = true := by
  decide +kernel

private theorem part5 : check 51 3 (List.range' 9 2) = true := by
  decide +kernel

private theorem part6 : check 51 3 (List.range' 11 2) = true := by
  decide +kernel

private theorem part7 : check 51 3 (List.range' 13 3) = true := by
  decide +kernel

private theorem part8 : check 51 3 (List.range' 16 7) = true := by
  decide +kernel

private theorem part9 : check 51 3 (List.range' 23 28) = true := by
  decide +kernel

-- Keep the scan opaque while combining its verified ranges.
attribute [local irreducible] check in
theorem check51_3 : check 51 3 (List.range' 1 50) = true := by
  have h1 := check_range_append part0 part1
  have h2 := check_range_append h1 part2
  have h3 := check_range_append h2 part3
  have h4 := check_range_append h3 part4
  have h5 := check_range_append h4 part5
  have h6 := check_range_append h5 part6
  have h7 := check_range_append h6 part7
  have h8 := check_range_append h7 part8
  simpa only [Nat.reduceAdd] using check_range_append h8 part9

end Erdos361.Certificates.LowBandsDense.Band5Top
