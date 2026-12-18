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

theorem cell011 : Range (83 / 7200) (167 / 14400) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 1, 4, 2171 / 734400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 7, 6, 487 / 243000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 8, 7, 167 / 86400⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 9, 7, 167 / 97920⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 10, 8, 167 / 109440⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 11, 9, 167 / 120000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 12, 9, 1 / 720⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 13, 12, 167 / 153600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 14, 13, 167 / 163200⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 15, 15, 167 / 180000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 16, 19, 3 / 4000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 17, 26, 167 / 230400⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 18, 38, 167 / 230400⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨83 / 7200, 167 / 14400, 19, 69, 1 / 2880⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem cell012 : Range (167 / 14400) (7 / 600) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨167 / 14400, 7 / 600, 1, 4, 91 / 30600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨167 / 14400, 7 / 600, 7, 6, 973 / 486000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨167 / 14400, 7 / 600, 8, 7, 7 / 3600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨167 / 14400, 7 / 600, 9, 7, 7 / 4080⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨167 / 14400, 7 / 600, 10, 8, 7 / 4560⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨167 / 14400, 7 / 600, 11, 9, 7 / 5000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨167 / 14400, 7 / 600, 12, 9, 49 / 36000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨167 / 14400, 7 / 600, 13, 12, 7 / 6400⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨167 / 14400, 7 / 600, 14, 13, 7 / 6800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨167 / 14400, 7 / 600, 15, 16, 7 / 7500⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨167 / 14400, 7 / 600, 16, 20, 7 / 9600⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨167 / 14400, 7 / 600, 17, 26, 7 / 9600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨167 / 14400, 7 / 600, 18, 40, 7 / 9600⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨167 / 14400, 7 / 600, 19, 77, 587 / 3379200⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem cell013 : Range (7 / 600) (357 / 30400) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨7 / 600, 357 / 30400, 1, 4, 91 / 30400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨7 / 600, 357 / 30400, 7, 6, 1 / 500⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 600, 357 / 30400, 8, 7, 119 / 60800⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 600, 357 / 30400, 9, 7, 21 / 12160⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 600, 357 / 30400, 10, 8, 357 / 231040⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨7 / 600, 357 / 30400, 11, 9, 1071 / 760000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨7 / 600, 357 / 30400, 12, 9, 1 / 750⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨7 / 600, 357 / 30400, 13, 12, 1071 / 972800⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨7 / 600, 357 / 30400, 14, 13, 22 / 21675⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨7 / 600, 357 / 30400, 15, 16, 357 / 380000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨7 / 600, 357 / 30400, 16, 20, 357 / 486400⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨7 / 600, 357 / 30400, 17, 27, 357 / 486400⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨7 / 600, 357 / 30400, 18, 42, 357 / 486400⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell014 : Range (357 / 30400) (539 / 45600) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 1, 4, 7007 / 2325600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 2, 4, 9181 / 3100800⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 3, 5, 539 / 216600⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 4, 5, 539 / 216600⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 5, 5, 433 / 180500⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 6, 6, 539 / 256500⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 7, 6, 6149 / 3078000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 8, 7, 539 / 273600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 9, 7, 539 / 310080⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 10, 8, 539 / 346560⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 11, 9, 539 / 380000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 12, 10, 99 / 76000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 13, 12, 539 / 486400⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 14, 13, 13019 / 13178400⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 15, 16, 539 / 570000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 16, 21, 539 / 729600⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 17, 29, 539 / 729600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨357 / 30400, 539 / 45600, 18, 45, 539 / 729600⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell015 : Range (539 / 45600) (721 / 60800) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 9 / 38000 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 9 / 38000 from
        max_le (by norm_num) (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 1, 4, 9373 / 3100800⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 6, 6, 721 / 342000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 7, 6, 3071 / 1539000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 8, 7, 721 / 364800⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 9, 7, 721 / 413440⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 10, 8, 721 / 462080⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 11, 9, 2163 / 1520000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 12, 10, 29 / 22800⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 13, 12, 2163 / 1945600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 14, 13, 721 / 729600⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 15, 17, 721 / 760000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 16, 21, 721 / 972800⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 17, 30, 721 / 972800⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨539 / 45600, 721 / 60800, 18, 48, 721 / 972800⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

end OrdinaryLowerCells

end Erdos361.Row0
