module

public import Erdos361.Certificates.T4Exclusion.Search
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Literal exclusion at order 32 (generated)

The pruned searches at every target, split by the first positive label of the support. -/

@[expose] public section

namespace Erdos361.Certificates.T4Exclusion

theorem slice32_4_1 : rootSlice 32 4 9 15 2 1 14 = true := by
  decide +kernel

theorem slice32_4_15 : rootSlice 32 4 9 15 2 15 17 = true := by
  decide +kernel

/-- The search at target `4`. -/
theorem search32_4 : search 32 4 9 15 2 31 1 1 [0] (initialState 32 4) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨1, 14, slice32_4_1, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩,
    ⟨15, 17, slice32_4_15, by norm_num, by norm_num⟩]

theorem slice32_8_1 : rootSlice 32 8 9 15 2 1 11 = true := by
  decide +kernel

theorem slice32_8_12 : rootSlice 32 8 9 15 2 12 20 = true := by
  decide +kernel

/-- The search at target `8`. -/
theorem search32_8 : search 32 8 9 15 2 31 1 1 [0] (initialState 32 8) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_8_1, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_8_12, by norm_num, by norm_num⟩]

theorem slice32_12_1 : rootSlice 32 12 9 15 2 1 12 = true := by
  decide +kernel

theorem slice32_12_13 : rootSlice 32 12 9 15 2 13 19 = true := by
  decide +kernel

/-- The search at target `12`. -/
theorem search32_12 : search 32 12 9 15 2 31 1 1 [0] (initialState 32 12) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨1, 12, slice32_12_1, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩,
    ⟨13, 19, slice32_12_13, by norm_num, by norm_num⟩]

theorem slice32_16_1 : rootSlice 32 16 9 15 2 1 9 = true := by
  decide +kernel

theorem slice32_16_10 : rootSlice 32 16 9 15 2 10 22 = true := by
  decide +kernel

/-- The search at target `16`. -/
theorem search32_16 : search 32 16 9 15 2 31 1 1 [0] (initialState 32 16) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_16_1, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_16_10, by norm_num, by norm_num⟩]

theorem slice32_20_1 : rootSlice 32 20 9 15 2 1 11 = true := by
  decide +kernel

theorem slice32_20_12 : rootSlice 32 20 9 15 2 12 20 = true := by
  decide +kernel

/-- The search at target `20`. -/
theorem search32_20 : search 32 20 9 15 2 31 1 1 [0] (initialState 32 20) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨1, 11, slice32_20_1, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩,
    ⟨12, 20, slice32_20_12, by norm_num, by norm_num⟩]

theorem slice32_24_1 : rootSlice 32 24 9 15 2 1 9 = true := by
  decide +kernel

theorem slice32_24_10 : rootSlice 32 24 9 15 2 10 22 = true := by
  decide +kernel

/-- The search at target `24`. -/
theorem search32_24 : search 32 24 9 15 2 31 1 1 [0] (initialState 32 24) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨1, 9, slice32_24_1, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩,
    ⟨10, 22, slice32_24_10, by norm_num, by norm_num⟩]

theorem slice32_28_1 : rootSlice 32 28 9 15 2 1 10 = true := by
  decide +kernel

theorem slice32_28_11 : rootSlice 32 28 9 15 2 11 21 = true := by
  decide +kernel

/-- The search at target `28`. -/
theorem search32_28 : search 32 28 9 15 2 31 1 1 [0] (initialState 32 28) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨1, 10, slice32_28_1, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩,
    ⟨11, 21, slice32_28_11, by norm_num, by norm_num⟩]

end Erdos361.Certificates.T4Exclusion
