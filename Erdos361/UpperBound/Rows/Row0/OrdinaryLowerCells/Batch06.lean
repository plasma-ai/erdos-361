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

theorem cell034 : Range (77 / 5440) (469 / 32640) := by
  apply ordinary_cell (n := 16) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 15 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 1, 4, 6097 / 1664640⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 4, 5, 1507 / 516800⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 5, 6, 469 / 183600⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 6, 6, 48307 / 20054016⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 7, 7, 469 / 221952⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 8, 8, 469 / 248064⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 9, 9, 469 / 272000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 10, 10, 12163 / 8062080⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 11, 12, 469 / 369920⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 12, 14, 469 / 408000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 13, 19, 469 / 522240⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 14, 27, 469 / 522240⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨77 / 5440, 469 / 32640, 15, 47, 7 / 8160⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem cell035 : Range (469 / 32640) (7 / 480) := by
  apply ordinary_cell (n := 16) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 14 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨469 / 32640, 7 / 480, 1, 4, 91 / 24480⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨469 / 32640, 7 / 480, 4, 5, 67 / 22800⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨469 / 32640, 7 / 480, 5, 6, 7 / 2700⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨469 / 32640, 7 / 480, 6, 6, 721 / 294912⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨469 / 32640, 7 / 480, 7, 7, 7 / 3264⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨469 / 32640, 7 / 480, 8, 8, 7 / 3648⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨469 / 32640, 7 / 480, 9, 9, 7 / 4000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨469 / 32640, 7 / 480, 10, 11, 23689 / 16124160⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨469 / 32640, 7 / 480, 11, 12, 7 / 5440⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨469 / 32640, 7 / 480, 12, 15, 7 / 6000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨469 / 32640, 7 / 480, 13, 20, 7 / 7680⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨469 / 32640, 7 / 480, 14, 30, 7 / 7680⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨469 / 32640, 7 / 480, 15, 55, 7 / 16320⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem cell036 : Range (7 / 480) (427 / 28800) := by
  apply ordinary_cell (n := 15) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 14 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨7 / 480, 427 / 28800, 1, 4, 5551 / 1468800⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨7 / 480, 427 / 28800, 4, 5, 43981 / 14745600⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 480, 427 / 28800, 5, 6, 427 / 162000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 480, 427 / 28800, 6, 6, 43981 / 17694720⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 480, 427 / 28800, 7, 7, 427 / 195840⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 480, 427 / 28800, 8, 8, 427 / 218880⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 480, 427 / 28800, 9, 9, 427 / 240000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 480, 427 / 28800, 10, 11, 427 / 288000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨7 / 480, 427 / 28800, 11, 13, 353 / 277440⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨7 / 480, 427 / 28800, 12, 16, 427 / 360000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨7 / 480, 427 / 28800, 13, 22, 427 / 460800⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨7 / 480, 427 / 28800, 14, 33, 427 / 460800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem cell037 : Range (427 / 28800) (287 / 19200) := by
  apply ordinary_cell (n := 15) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 14 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 1, 4, 3731 / 979200⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 4, 5, 29561 / 9830400⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 5, 6, 287 / 108000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 6, 7, 287 / 115200⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 7, 7, 287 / 130560⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 8, 8, 533 / 273600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 9, 9, 287 / 160000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 10, 11, 287 / 192000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 11, 13, 1277 / 1036800⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 12, 17, 823 / 720000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 13, 24, 287 / 307200⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨427 / 28800, 287 / 19200, 14, 38, 287 / 307200⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem cell038 : Range (287 / 19200) (217 / 14400) := by
  apply ordinary_cell (n := 15) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 14 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 1, 4, 2821 / 734400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 4, 5, 22351 / 7372800⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 5, 6, 217 / 81000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 6, 7, 217 / 86400⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 7, 7, 217 / 97920⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 8, 8, 353 / 182400⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 9, 9, 217 / 120000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 10, 12, 217 / 153600⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 11, 13, 217 / 180000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 12, 17, 523 / 480000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 13, 25, 217 / 230400⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨287 / 19200, 217 / 14400, 14, 41, 217 / 230400⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem cell039 : Range (217 / 14400) (581 / 38400) := by
  apply ordinary_cell (n := 15) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 14 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 2, W (2 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 2 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 1, 4, 7553 / 1958400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c4 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 4, 5, 59843 / 19660800⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 5, 6, 13903 / 5184000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 6, 7, 581 / 230400⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 7, 7, 581 / 261120⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 8, 9, 629 / 328320⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 9, 9, 641 / 360000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 10, 12, 581 / 409600⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 11, 14, 581 / 480000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 12, 18, 373 / 360000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 13, 26, 581 / 614400⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨217 / 14400, 581 / 38400, 14, 44, 7 / 7680⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

end OrdinaryLowerCells

end Erdos361.Row0
