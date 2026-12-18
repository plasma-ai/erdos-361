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

theorem cell060 : Range (119 / 6240) (7 / 360) := by
  apply ordinary_cell (n := 12) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨119 / 6240, 7 / 360, 1, 4, 399 / 81920⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨119 / 6240, 7 / 360, 2, 5, 7 / 1710⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨119 / 6240, 7 / 360, 3, 5, 721 / 184320⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨119 / 6240, 7 / 360, 4, 6, 319 / 97200⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨119 / 6240, 7 / 360, 5, 7, 46 / 16065⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨119 / 6240, 7 / 360, 6, 8, 99 / 39520⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨119 / 6240, 7 / 360, 7, 10, 341 / 156000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨119 / 6240, 7 / 360, 8, 12, 7 / 4080⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨119 / 6240, 7 / 360, 9, 15, 7 / 4500⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨119 / 6240, 7 / 360, 10, 22, 7 / 5760⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨119 / 6240, 7 / 360, 11, 42, 7 / 12480⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem cell061 : Range (7 / 360) (7 / 352) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨7 / 360, 7 / 352, 1, 4, 3591 / 720896⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨7 / 360, 7 / 352, 2, 5, 7 / 1672⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨7 / 360, 7 / 352, 3, 5, 721 / 180224⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 360, 7 / 352, 4, 6, 3605 / 1081344⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 360, 7 / 352, 5, 7, 35 / 11968⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 360, 7 / 352, 6, 8, 329 / 131072⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 360, 7 / 352, 7, 10, 19 / 9000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 360, 7 / 352, 8, 13, 59 / 34680⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 360, 7 / 352, 9, 16, 13 / 9000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 360, 7 / 352, 10, 25, 7 / 5632⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell062 : Range (7 / 352) (637 / 31680) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨7 / 352, 637 / 31680, 1, 4, 36309 / 7208960⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨7 / 352, 637 / 31680, 2, 5, 637 / 150480⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨7 / 352, 637 / 31680, 3, 5, 65611 / 16220160⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 352, 637 / 31680, 4, 6, 65611 / 19464192⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 352, 637 / 31680, 5, 7, 637 / 215424⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 352, 637 / 31680, 6, 8, 29939 / 11796480⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 352, 637 / 31680, 7, 10, 4459 / 2154240⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 352, 637 / 31680, 8, 13, 463 / 285120⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 352, 637 / 31680, 9, 18, 43 / 33000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 352, 637 / 31680, 10, 28, 637 / 506880⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell063 : Range (637 / 31680) (161 / 7920) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 1, 4, 9177 / 1802240⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 2, 5, 161 / 37620⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 3, 5, 16583 / 4055040⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 4, 6, 16583 / 4866048⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 5, 7, 161 / 53856⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 6, 9, 161 / 66000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 7, 11, 161 / 79200⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 8, 13, 161 / 99000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 9, 18, 161 / 126720⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨637 / 31680, 161 / 7920, 10, 30, 161 / 126720⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell064 : Range (161 / 7920) (287 / 14080) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 1, 4, 147231 / 28835840⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 2, 5, 287 / 66880⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 3, 5, 29561 / 7208960⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 4, 6, 29561 / 8650752⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 5, 7, 269 / 89760⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 6, 9, 861 / 352000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 7, 11, 287 / 140800⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 8, 13, 287 / 176000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 9, 19, 287 / 225280⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨161 / 7920, 287 / 14080, 10, 32, 7 / 5760⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell065 : Range (287 / 14080) (5173 / 253440) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 1, 4, 294861 / 57671680⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 2, 5, 5173 / 1203840⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 3, 5, 532819 / 129761280⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 4, 6, 532819 / 155713536⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 5, 7, 2581 / 861696⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 6, 9, 5173 / 2112000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 7, 11, 5173 / 2534400⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 8, 13, 5173 / 3168000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 9, 19, 5173 / 4055040⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨287 / 14080, 5173 / 253440, 10, 33, 7 / 6144⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell066 : Range (5173 / 253440) (3451 / 168960) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 1, 4, 590121 / 115343360⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 2, 5, 3451 / 802560⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 3, 5, 355453 / 86507520⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 4, 6, 355453 / 103809024⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 5, 7, 2867 / 957440⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 6, 9, 3451 / 1408000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 7, 11, 3451 / 1689600⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 8, 13, 3451 / 2112000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 9, 19, 3451 / 2703360⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨5173 / 253440, 3451 / 168960, 10, 33, 203 / 184320⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem cell067 : Range (3451 / 168960) (1883 / 92160) := by
  apply ordinary_cell (n := 11) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 10 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 1, 4, 107331 / 20971520⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 2, 5, 1883 / 437760⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 3, 5, 193949 / 47185920⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 4, 6, 193949 / 56623104⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 5, 7, 51599 / 17233920⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 6, 9, 1883 / 768000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 7, 11, 1883 / 921600⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 8, 13, 1883 / 1152000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 9, 19, 1883 / 1474560⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨3451 / 168960, 1883 / 92160, 10, 34, 133 / 122880⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end OrdinaryLowerCells

end Erdos361.Row0
