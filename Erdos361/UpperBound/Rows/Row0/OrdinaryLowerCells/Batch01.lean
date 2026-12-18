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

theorem cell005 : Range (41 / 3600) (329 / 28800) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 1, 4, 4277 / 1468800⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 7, 6, 61 / 30375⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 8, 7, 329 / 172800⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 9, 7, 329 / 195840⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 10, 8, 329 / 218880⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 11, 9, 23 / 16416⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 12, 9, 329 / 240000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 13, 11, 329 / 288000⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 14, 12, 329 / 326400⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 15, 15, 329 / 360000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 16, 18, 1 / 1200⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 17, 24, 329 / 460800⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨41 / 3600, 329 / 28800, 18, 34, 329 / 460800⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell006 : Range (329 / 28800) (11 / 960) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨329 / 28800, 11 / 960, 1, 4, 143 / 48960⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨329 / 28800, 11 / 960, 7, 6, 1951 / 972000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨329 / 28800, 11 / 960, 8, 7, 11 / 5760⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨329 / 28800, 11 / 960, 9, 7, 11 / 6528⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨329 / 28800, 11 / 960, 10, 8, 11 / 7296⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨329 / 28800, 11 / 960, 11, 9, 61 / 43776⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨329 / 28800, 11 / 960, 12, 9, 11 / 8000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨329 / 28800, 11 / 960, 13, 11, 11 / 9600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨329 / 28800, 11 / 960, 14, 12, 11 / 10880⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨329 / 28800, 11 / 960, 15, 15, 11 / 12000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨329 / 28800, 11 / 960, 16, 19, 13 / 16000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨329 / 28800, 11 / 960, 17, 24, 11 / 15360⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨329 / 28800, 11 / 960, 18, 35, 11 / 15360⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell007 : Range (11 / 960) (661 / 57600) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨11 / 960, 661 / 57600, 1, 4, 8593 / 2937600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨11 / 960, 661 / 57600, 7, 6, 13 / 6480⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨11 / 960, 661 / 57600, 8, 7, 661 / 345600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨11 / 960, 661 / 57600, 9, 7, 661 / 391680⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨11 / 960, 661 / 57600, 10, 8, 661 / 437760⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨11 / 960, 661 / 57600, 11, 9, 91 / 65664⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨11 / 960, 661 / 57600, 12, 9, 661 / 480000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨11 / 960, 661 / 57600, 13, 11, 661 / 576000⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨11 / 960, 661 / 57600, 14, 12, 661 / 652800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨11 / 960, 661 / 57600, 15, 15, 661 / 720000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨11 / 960, 661 / 57600, 16, 19, 19 / 24000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨11 / 960, 661 / 57600, 17, 25, 661 / 921600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨11 / 960, 661 / 57600, 18, 36, 661 / 921600⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell008 : Range (661 / 57600) (331 / 28800) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 1, 4, 4303 / 1468800⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 7, 6, 3899 / 1944000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 8, 7, 331 / 172800⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 9, 7, 331 / 195840⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 10, 8, 331 / 218880⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 11, 9, 121 / 87552⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 12, 9, 331 / 240000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 13, 12, 331 / 307200⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 14, 12, 331 / 326400⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 15, 15, 331 / 360000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 16, 19, 1 / 1280⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 17, 25, 331 / 460800⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨661 / 57600, 331 / 28800, 18, 36, 331 / 460800⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell009 : Range (331 / 28800) (221 / 19200) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 1, 4, 169 / 57600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 7, 6, 1949 / 972000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 8, 7, 221 / 115200⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 9, 7, 13 / 7680⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 10, 8, 221 / 145920⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 11, 9, 221 / 160000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 12, 9, 221 / 160000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 13, 12, 221 / 204800⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 14, 12, 13 / 12800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 15, 15, 221 / 240000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 16, 19, 37 / 48000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 17, 25, 221 / 307200⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 18, 37, 221 / 307200⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨331 / 28800, 221 / 19200, 19, 66, 1 / 2304⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem cell010 : Range (221 / 19200) (83 / 7200) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 1, 4, 1079 / 367200⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 7, 6, 433 / 216000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 8, 7, 83 / 43200⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 9, 7, 83 / 48960⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 10, 8, 83 / 54720⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 11, 9, 83 / 60000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 12, 9, 83 / 60000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 13, 12, 83 / 76800⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 14, 13, 83 / 81600⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 15, 15, 83 / 90000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 16, 19, 73 / 96000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 17, 25, 83 / 115200⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 18, 37, 83 / 115200⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨221 / 19200, 83 / 7200, 19, 68, 1 / 2560⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

end OrdinaryLowerCells

end Erdos361.Row0
