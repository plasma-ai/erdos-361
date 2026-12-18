module

public import Erdos361.UpperBound.Rows.Row0.OrdinaryCells
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
import Mathlib.Tactic.NormNum

/-! # Ordinary window cells for the middle central range -/

@[expose] public section

namespace Erdos361.Row0

open Row0Ranges (Range)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace OrdinaryMiddleCells

theorem cell012 : Range (13 / 360) (53 / 1440) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨13 / 360, 53 / 1440, 1, 5, 13 / 1710⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨13 / 360, 53 / 1440, 2, 6, 5459 / 884736⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨13 / 360, 53 / 1440, 3, 8, 27401 / 5898240⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨13 / 360, 53 / 1440, 4, 11, 53 / 14400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨13 / 360, 53 / 1440, 5, 19, 1 / 480⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell013 : Range (53 / 1440) (3 / 80) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨53 / 1440, 3 / 80, 1, 5, 11 / 1425⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨53 / 1440, 3 / 80, 2, 6, 103 / 16384⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨53 / 1440, 3 / 80, 3, 8, 1551 / 327680⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨53 / 1440, 3 / 80, 4, 12, 21 / 6400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨53 / 1440, 3 / 80, 5, 21, 531 / 286720⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell014 : Range (3 / 80) (109 / 2880) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨3 / 80, 109 / 2880, 1, 5, 7 / 900⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨3 / 80, 109 / 2880, 2, 6, 11227 / 1769472⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨3 / 80, 109 / 2880, 3, 8, 56353 / 11796480⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨3 / 80, 109 / 2880, 4, 12, 763 / 230400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨3 / 80, 109 / 2880, 5, 22, 6431 / 3604480⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell015 : Range (109 / 2880) (11 / 288) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨109 / 2880, 11 / 288, 1, 5, 67 / 8550⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨109 / 2880, 11 / 288, 2, 6, 5665 / 884736⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨109 / 2880, 11 / 288, 3, 8, 5687 / 1179648⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨109 / 2880, 11 / 288, 4, 12, 77 / 23040⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨109 / 2880, 11 / 288, 5, 23, 5863 / 3391488⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell016 : Range (11 / 288) (49 / 1280) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨11 / 288, 49 / 1280, 1, 5, 179 / 22800⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨11 / 288, 49 / 1280, 2, 6, 5047 / 786432⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨11 / 288, 49 / 1280, 3, 8, 25333 / 5242880⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨11 / 288, 49 / 1280, 4, 12, 343 / 102400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨11 / 288, 49 / 1280, 5, 24, 26117 / 15728640⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell017 : Range (49 / 1280) (883 / 23040) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨49 / 1280, 883 / 23040, 1, 5, 43 / 5472⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨49 / 1280, 883 / 23040, 2, 6, 90949 / 14155776⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨49 / 1280, 883 / 23040, 3, 8, 456511 / 94371840⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨49 / 1280, 883 / 23040, 4, 12, 6181 / 1843200⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨49 / 1280, 883 / 23040, 5, 24, 470639 / 283115520⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell018 : Range (883 / 23040) (221 / 5760) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨883 / 23040, 221 / 5760, 1, 5, 269 / 34200⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨883 / 23040, 221 / 5760, 2, 6, 22763 / 3538944⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨883 / 23040, 221 / 5760, 3, 8, 114257 / 23592960⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨883 / 23040, 221 / 5760, 4, 13, 589 / 192000⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨883 / 23040, 221 / 5760, 5, 24, 117793 / 70778880⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell019 : Range (221 / 5760) (37 / 960) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨221 / 5760, 37 / 960, 1, 5, 3 / 380⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨221 / 5760, 37 / 960, 2, 6, 3811 / 589824⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨221 / 5760, 37 / 960, 3, 8, 19129 / 3932160⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨221 / 5760, 37 / 960, 4, 13, 49 / 16000⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨221 / 5760, 37 / 960, 5, 25, 3959 / 2457600⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell020 : Range (37 / 960) (89 / 2304) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨37 / 960, 89 / 2304, 1, 5, 541 / 68400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨37 / 960, 89 / 2304, 2, 6, 45835 / 7077888⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨37 / 960, 89 / 2304, 3, 8, 46013 / 9437184⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨37 / 960, 89 / 2304, 4, 13, 89 / 29184⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨37 / 960, 89 / 2304, 5, 25, 9523 / 5898240⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell021 : Range (89 / 2304) (223 / 5760) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨89 / 2304, 223 / 5760, 1, 5, 271 / 34200⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨89 / 2304, 223 / 5760, 2, 6, 22969 / 3538944⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨89 / 2304, 223 / 5760, 3, 8, 115291 / 23592960⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨89 / 2304, 223 / 5760, 4, 13, 223 / 72960⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  have h5 : W 5 ≤ 1 / 640 := (hW.site 5).trans (max_le (by norm_num) (by norm_num; linarith))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell022 : Range (223 / 5760) (7 / 180) := by
  apply ordinary_cell (n := 6) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨223 / 5760, 7 / 180, 1, 5, 34 / 4275⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨223 / 5760, 7 / 180, 2, 6, 721 / 110592⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨223 / 5760, 7 / 180, 3, 8, 3619 / 737280⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨223 / 5760, 7 / 180, 4, 13, 7 / 2280⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  have h5 : W 5 ≤ 1 / 960 := (hW.site 5).trans (max_le (by norm_num) (by norm_num; linarith))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5]

theorem cell023 : Range (7 / 180) (29 / 720) := by
  apply ordinary_cell (n := 5) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨7 / 180, 29 / 720, 1, 5, 7 / 855⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨7 / 180, 29 / 720, 2, 6, 2987 / 442368⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨7 / 180, 29 / 720, 3, 8, 14993 / 2949120⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 180, 29 / 720, 4, 13, 29 / 9120⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4]

theorem cell024 : Range (29 / 720) (1 / 24) := by
  apply ordinary_cell (n := 5) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 4 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨29 / 720, 1 / 24, 1, 5, 4 / 475⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨29 / 720, 1 / 24, 2, 6, 515 / 73728⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨29 / 720, 1 / 24, 3, 9, 173 / 36864⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨29 / 720, 1 / 24, 4, 14, 523 / 172032⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4]

end OrdinaryMiddleCells

end Erdos361.Row0
