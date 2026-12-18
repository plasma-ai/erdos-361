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

theorem cell053 : Range (109 / 6240) (11 / 624) := by
  apply ordinary_cell (n := 13) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨109 / 6240, 11 / 624, 1, 4, 283 / 63648⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨109 / 6240, 11 / 624, 2, 5, 11 / 2964⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨109 / 6240, 11 / 624, 3, 5, 269 / 74100⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨109 / 6240, 11 / 624, 4, 6, 11 / 3510⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨109 / 6240, 11 / 624, 5, 6, 5665 / 1916928⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨109 / 6240, 11 / 624, 6, 7, 817 / 318240⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨109 / 6240, 11 / 624, 7, 9, 11 / 5200⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨109 / 6240, 11 / 624, 8, 10, 431 / 237120⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨109 / 6240, 11 / 624, 9, 13, 1847 / 1202240⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨109 / 6240, 11 / 624, 10, 16, 43 / 31200⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨109 / 6240, 11 / 624, 11, 23, 11 / 9984⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨109 / 6240, 11 / 624, 12, 41, 1 / 1280⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem cell054 : Range (11 / 624) (37 / 2080) := by
  apply ordinary_cell (n := 13) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨11 / 624, 37 / 2080, 1, 4, 2851 / 636480⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨11 / 624, 37 / 2080, 2, 5, 37 / 9880⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨11 / 624, 37 / 2080, 3, 5, 541 / 148200⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨11 / 624, 37 / 2080, 4, 6, 37 / 11700⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨11 / 624, 37 / 2080, 5, 7, 37 / 12480⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨11 / 624, 37 / 2080, 6, 7, 19129 / 7454720⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨11 / 624, 37 / 2080, 7, 9, 111 / 52000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨11 / 624, 37 / 2080, 8, 11, 71 / 39520⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨11 / 624, 37 / 2080, 9, 13, 2711 / 1803360⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨11 / 624, 37 / 2080, 10, 16, 103 / 78000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨11 / 624, 37 / 2080, 11, 24, 37 / 33280⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨11 / 624, 37 / 2080, 12, 45, 1 / 1920⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem cell055 : Range (37 / 2080) (7 / 390) := by
  apply ordinary_cell (n := 13) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨37 / 2080, 7 / 390, 1, 4, 359 / 79560⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨37 / 2080, 7 / 390, 2, 5, 14 / 3705⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨37 / 2080, 7 / 390, 3, 5, 68 / 18525⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨37 / 2080, 7 / 390, 4, 6, 28 / 8775⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨37 / 2080, 7 / 390, 5, 7, 7 / 2340⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨37 / 2080, 7 / 390, 6, 8, 479 / 199680⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨37 / 2080, 7 / 390, 7, 9, 7 / 3250⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨37 / 2080, 7 / 390, 8, 11, 7 / 3900⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨37 / 2080, 7 / 390, 9, 13, 997 / 673920⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨37 / 2080, 7 / 390, 10, 17, 197 / 156000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨37 / 2080, 7 / 390, 11, 26, 7 / 6240⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨37 / 2080, 7 / 390, 12, 51, 77 / 199680⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem cell056 : Range (7 / 390) (343 / 18720) := by
  apply ordinary_cell (n := 12) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨7 / 390, 343 / 18720, 1, 4, 19551 / 4259840⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨7 / 390, 343 / 18720, 2, 5, 343 / 88920⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨7 / 390, 343 / 18720, 3, 5, 29 / 7800⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 390, 343 / 18720, 4, 6, 251 / 77760⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 390, 343 / 18720, 5, 7, 343 / 112320⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 390, 343 / 18720, 6, 8, 343 / 142272⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 390, 343 / 18720, 7, 9, 343 / 156000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 390, 343 / 18720, 8, 11, 343 / 187200⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 390, 343 / 18720, 9, 13, 343 / 234000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 390, 343 / 18720, 10, 18, 47 / 39000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨7 / 390, 343 / 18720, 11, 27, 343 / 299520⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem cell057 : Range (343 / 18720) (35 / 1872) := by
  apply ordinary_cell (n := 12) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 1, 4, 1995 / 425984⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 2, 5, 35 / 8892⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 3, 5, 93 / 24700⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 4, 6, 631 / 194400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 5, 7, 323 / 112320⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 6, 8, 175 / 71136⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 7, 9, 7 / 3120⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 8, 11, 7 / 3744⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 9, 13, 7 / 4680⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 10, 19, 35 / 29952⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨343 / 18720, 35 / 1872, 11, 31, 35 / 29952⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem cell058 : Range (35 / 1872) (707 / 37440) := by
  apply ordinary_cell (n := 12) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 1, 4, 40299 / 8519680⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 2, 5, 707 / 177840⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 3, 5, 72821 / 19169280⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 4, 6, 2531 / 777600⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 5, 7, 4763 / 1670760⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 6, 8, 707 / 284544⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 7, 9, 529 / 234000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 8, 12, 707 / 424320⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 9, 14, 707 / 468000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 10, 20, 707 / 599040⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨35 / 1872, 707 / 37440, 11, 35, 7 / 6240⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem cell059 : Range (707 / 37440) (119 / 6240) := by
  apply ordinary_cell (n := 12) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 11 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 1, 4, 20349 / 4259840⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 2, 5, 119 / 29640⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 3, 5, 12257 / 3194880⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 4, 6, 47 / 14400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 5, 7, 53 / 18564⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 6, 8, 119 / 47424⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 7, 9, 2081 / 936000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 8, 12, 7 / 4160⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 9, 15, 119 / 78000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 10, 21, 119 / 99840⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨707 / 37440, 119 / 6240, 11, 38, 7 / 8320⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end OrdinaryLowerCells

end Erdos361.Row0
