module

public import Erdos361.UpperBound.Rows.Row0.OrdinaryCells
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
import Mathlib.Tactic.NormNum

/-! # Ordinary window cells for the lower central range -/

@[expose] public section

namespace Erdos361.Row0

open Row0Ranges (Range)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace OrdinaryLowerCells

theorem cell077 : Range (49 / 2200) (301 / 13200) := by
  apply ordinary_cell (n := 10) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 9 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 3, W (1 + i) ≤ 4 * 3 * a / 19 + 0 :=
    (hW.group 1 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((3 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c4 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 4, 7, 1016 / 294525⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 5, 8, 733 / 250800⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 6, 10, 67 / 27500⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 7, 13, 1417 / 762960⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 8, 18, 59 / 41250⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨49 / 2200, 301 / 13200, 9, 30, 7 / 5280⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h4, h5, h6, h7, h8, h9]

theorem cell078 : Range (301 / 13200) (7 / 300) := by
  apply ordinary_cell (n := 10) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 7 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 3, W (1 + i) ≤ 4 * 3 * a / 19 + 0 :=
    (hW.group 1 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((3 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c4 : PureWindowCell := ⟨301 / 13200, 7 / 300, 4, 7, 31 / 8925⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨301 / 13200, 7 / 300, 5, 8, 3619 / 1228800⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨301 / 13200, 7 / 300, 6, 10, 49 / 20400⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨301 / 13200, 7 / 300, 7, 13, 7 / 3750⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨301 / 13200, 7 / 300, 8, 19, 7 / 4800⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨301 / 13200, 7 / 300, 9, 36, 763 / 1105920⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h4, h5, h6, h7, h8, h9]

theorem cell079 : Range (7 / 300) (1 / 42) := by
  apply ordinary_cell (n := 9) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 7 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 2, W (1 + i) ≤ 4 * 2 * a / 19 + 1 / 1500 :=
    (hW.group 1 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 1 / 1500 from
        max_le (by norm_num) (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c3 : PureWindowCell := ⟨7 / 300, 1 / 42, 3, 6, 233 / 56700⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 300, 1 / 42, 4, 7, 5 / 1428⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 300, 1 / 42, 5, 8, 517 / 172032⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 300, 1 / 42, 6, 10, 1 / 408⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 300, 1 / 42, 7, 13, 1 / 525⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 300, 1 / 42, 8, 20, 1 / 672⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h3, h4, h5, h6, h7, h8]

end OrdinaryLowerCells

end Erdos361.Row0
