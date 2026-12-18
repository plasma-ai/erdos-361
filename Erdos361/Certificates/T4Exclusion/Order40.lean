module

public import Erdos361.Certificates.T4Exclusion.Search
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Literal exclusion at order 40 (generated)

The pruned searches at every target, split by the first positive label of the support. -/

@[expose] public section

namespace Erdos361.Certificates.T4Exclusion

theorem slice40_20_1 : rootSlice 40 20 11 19 2 1 1 = true := by
  decide +kernel

theorem slice40_20_2 : rootSlice 40 20 11 19 2 2 1 = true := by
  decide +kernel

theorem slice40_20_3 : rootSlice 40 20 11 19 2 3 1 = true := by
  decide +kernel

theorem slice40_20_4 : rootSlice 40 20 11 19 2 4 2 = true := by
  decide +kernel

theorem slice40_20_6 : rootSlice 40 20 11 19 2 6 1 = true := by
  decide +kernel

theorem slice40_20_7 : rootSlice 40 20 11 19 2 7 1 = true := by
  decide +kernel

theorem slice40_20_8 : rootSlice 40 20 11 19 2 8 1 = true := by
  decide +kernel

theorem slice40_20_9 : rootSlice 40 20 11 19 2 9 3 = true := by
  decide +kernel

theorem slice40_20_12 : rootSlice 40 20 11 19 2 12 4 = true := by
  decide +kernel

theorem slice40_20_16 : rootSlice 40 20 11 19 2 16 10 = true := by
  decide +kernel

theorem slice40_20_26 : rootSlice 40 20 11 19 2 26 14 = true := by
  decide +kernel

/-- The search at target `20`. -/
theorem search40_20 : search 40 20 11 19 2 39 1 1 [0] (initialState 40 20) = true := by
  refine search_of_rootSlices (by norm_num) (by norm_num) fun r h₁ h₂ => ?_
  interval_cases r
  exacts [⟨1, 1, slice40_20_1, by norm_num, by norm_num⟩,
    ⟨2, 1, slice40_20_2, by norm_num, by norm_num⟩,
    ⟨3, 1, slice40_20_3, by norm_num, by norm_num⟩,
    ⟨4, 2, slice40_20_4, by norm_num, by norm_num⟩,
    ⟨4, 2, slice40_20_4, by norm_num, by norm_num⟩,
    ⟨6, 1, slice40_20_6, by norm_num, by norm_num⟩,
    ⟨7, 1, slice40_20_7, by norm_num, by norm_num⟩,
    ⟨8, 1, slice40_20_8, by norm_num, by norm_num⟩,
    ⟨9, 3, slice40_20_9, by norm_num, by norm_num⟩,
    ⟨9, 3, slice40_20_9, by norm_num, by norm_num⟩,
    ⟨9, 3, slice40_20_9, by norm_num, by norm_num⟩,
    ⟨12, 4, slice40_20_12, by norm_num, by norm_num⟩,
    ⟨12, 4, slice40_20_12, by norm_num, by norm_num⟩,
    ⟨12, 4, slice40_20_12, by norm_num, by norm_num⟩,
    ⟨12, 4, slice40_20_12, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨16, 10, slice40_20_16, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩,
    ⟨26, 14, slice40_20_26, by norm_num, by norm_num⟩]

end Erdos361.Certificates.T4Exclusion
