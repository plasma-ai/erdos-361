module

public import Erdos361.Certificates.T4Exclusion.Search
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Literal exclusion at order 36 (generated)

The pruned searches at every target, split by the first positive label of the support. -/

@[expose] public section

namespace Erdos361.Certificates.T4Exclusion

theorem slice36_12_1 : rootSlice 36 12 10 17 2 1 4 = true := by
  decide +kernel

theorem slice36_12_5 : rootSlice 36 12 10 17 2 5 3 = true := by
  decide +kernel

theorem slice36_12_8 : rootSlice 36 12 10 17 2 8 5 = true := by
  decide +kernel

theorem slice36_12_13 : rootSlice 36 12 10 17 2 13 23 = true := by
  decide +kernel

/-- The search at target `12`. -/
theorem search36_12 : search 36 12 10 17 2 35 1 1 [0] (initialState 36 12) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 4, slice36_12_1, by norm_num, by norm_num⟩,
    ⟨1, 4, slice36_12_1, by norm_num, by norm_num⟩,
    ⟨1, 4, slice36_12_1, by norm_num, by norm_num⟩,
    ⟨1, 4, slice36_12_1, by norm_num, by norm_num⟩,
    ⟨5, 3, slice36_12_5, by norm_num, by norm_num⟩,
    ⟨5, 3, slice36_12_5, by norm_num, by norm_num⟩,
    ⟨5, 3, slice36_12_5, by norm_num, by norm_num⟩,
    ⟨8, 5, slice36_12_8, by norm_num, by norm_num⟩,
    ⟨8, 5, slice36_12_8, by norm_num, by norm_num⟩,
    ⟨8, 5, slice36_12_8, by norm_num, by norm_num⟩,
    ⟨8, 5, slice36_12_8, by norm_num, by norm_num⟩,
    ⟨8, 5, slice36_12_8, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩,
    ⟨13, 23, slice36_12_13, by norm_num, by norm_num⟩]

theorem slice36_24_1 : rootSlice 36 24 10 17 2 1 2 = true := by
  decide +kernel

theorem slice36_24_3 : rootSlice 36 24 10 17 2 3 4 = true := by
  decide +kernel

theorem slice36_24_7 : rootSlice 36 24 10 17 2 7 4 = true := by
  decide +kernel

theorem slice36_24_11 : rootSlice 36 24 10 17 2 11 25 = true := by
  decide +kernel

/-- The search at target `24`. -/
theorem search36_24 : search 36 24 10 17 2 35 1 1 [0] (initialState 36 24) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 2, slice36_24_1, by norm_num, by norm_num⟩,
    ⟨1, 2, slice36_24_1, by norm_num, by norm_num⟩,
    ⟨3, 4, slice36_24_3, by norm_num, by norm_num⟩,
    ⟨3, 4, slice36_24_3, by norm_num, by norm_num⟩,
    ⟨3, 4, slice36_24_3, by norm_num, by norm_num⟩,
    ⟨3, 4, slice36_24_3, by norm_num, by norm_num⟩,
    ⟨7, 4, slice36_24_7, by norm_num, by norm_num⟩,
    ⟨7, 4, slice36_24_7, by norm_num, by norm_num⟩,
    ⟨7, 4, slice36_24_7, by norm_num, by norm_num⟩,
    ⟨7, 4, slice36_24_7, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩,
    ⟨11, 25, slice36_24_11, by norm_num, by norm_num⟩]

end Erdos361.Certificates.T4Exclusion
