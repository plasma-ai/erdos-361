module

public import Erdos361.Exact.OuterTableRows
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.OuterRowApprox
import Erdos361.Exact.OuterTableFlags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Square-root estimates from the finite outer table -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- Each maximum has a winning row from the fixed list for the band.
Only the lower interval row can contribute a square-root term. -/
theorem square_root_outer_band {k : ℕ} {s : ℝ} (hk : 6 ≤ k)
    (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (he : ∀ᶠ n : ℕ in atTop, OuterTarget k n →
      maximumSizeReal s n = outerBandLow k s ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = outerBandHigh k s (n - ⌊(1 - s) * n⌋₊ - 1) n) :
    SquareRootBound s (OuterTarget k) ∧ SquareRootBound (1 - s) (OuterTarget k) := by
  classical
  have hs : 0 < s := lt_trans (by positivity) hl
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hhalf : s < 1 / 2 := hu.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  constructor
  · apply square_root_of_rows hs ((outerRowList k).image (OuterRow.slope k s)) (4 * k + 30)
    filter_upwards [he, eventually_gt_atTop 0] with n h hn
    intro ht
    obtain ⟨r, hr, hmax⟩ := exists_mem_eq_sup (outerRows k s n) (outer_rows_nonempty hk hn ht)
      (OuterRow.low k ⌊s * n⌋₊ n)
    rw [(h ht).1, outerBandLow, hmax]
    rcases outer_row_low hk hl hu ht (mem_outerRows.mp hr) with hrow | hrow
    · exact Or.inl ⟨_, mem_image_of_mem _ (mem_filter.mp hr).1, hrow⟩
    · exact Or.inr ⟨hhalf, hrow⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨(outerRowList k).image (fun r => 1 / 2 - s + r.slope k s), 4 * k + 30, ?_⟩
    filter_upwards [he, eventually_gt_atTop 0] with n h hn
    intro ht
    obtain ⟨r, hr, hmax⟩ := exists_mem_eq_sup (outerRows k s n) (outer_rows_nonempty hk hn ht)
      (OuterRow.high k (n - ⌊(1 - s) * n⌋₊ - 1) n)
    rw [(h ht).2, outerBandHigh, hmax]
    exact ⟨_, mem_image_of_mem _ (mem_filter.mp hr).1,
      outer_row_high hk hl hu ht (mem_outerRows.mp hr)⟩

end Erdos361.Reciprocal
