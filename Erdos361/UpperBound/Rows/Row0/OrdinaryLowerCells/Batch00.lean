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

theorem cell000 : Range (11 / 1000) (199 / 18000) := by
  apply ordinary_cell (n := 21) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 1, 4, 2587 / 918000⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 2, 4, 2587 / 918000⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 3, 5, 199 / 85500⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 4, 5, 199 / 85500⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 5, 5, 199 / 85500⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 6, 6, 199 / 101250⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 7, 6, 199 / 101250⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 8, 6, 20497 / 11059200⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 9, 7, 127 / 75000⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 10, 8, 199 / 129600⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 11, 8, 199 / 136800⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 12, 9, 199 / 150000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 13, 10, 199 / 171000⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 14, 12, 199 / 192000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 15, 13, 1607 / 1734000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 16, 16, 199 / 225000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 17, 20, 199 / 288000⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 18, 27, 199 / 288000⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 19, 40, 199 / 288000⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  let c20 : PureWindowCell := ⟨11 / 1000, 199 / 18000, 20, 74, 7 / 24000⟩
  have h20 := hW.pure c20 (by simpa [c20] using hlo) (by simpa [c20] using hhi) (by dsimp only [c20]; decide +kernel)
  norm_num [c20, PureWindowCell.trim] at h20
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]

theorem cell001 : Range (199 / 18000) (1 / 90) := by
  apply ordinary_cell (n := 21) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨199 / 18000, 1 / 90, 1, 4, 13 / 4590⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨199 / 18000, 1 / 90, 2, 4, 13 / 4590⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨199 / 18000, 1 / 90, 3, 5, 2 / 855⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨199 / 18000, 1 / 90, 4, 5, 2 / 855⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨199 / 18000, 1 / 90, 5, 5, 2 / 855⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨199 / 18000, 1 / 90, 6, 6, 4 / 2025⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨199 / 18000, 1 / 90, 7, 6, 4 / 2025⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨199 / 18000, 1 / 90, 8, 6, 103 / 55296⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨199 / 18000, 1 / 90, 9, 7, 451 / 267750⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨199 / 18000, 1 / 90, 10, 8, 1 / 648⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨199 / 18000, 1 / 90, 11, 8, 1 / 684⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨199 / 18000, 1 / 90, 12, 9, 1 / 750⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨199 / 18000, 1 / 90, 13, 10, 1 / 855⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨199 / 18000, 1 / 90, 14, 12, 1 / 960⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨199 / 18000, 1 / 90, 15, 13, 1 / 1080⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨199 / 18000, 1 / 90, 16, 16, 1 / 1125⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨199 / 18000, 1 / 90, 17, 21, 1 / 1440⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨199 / 18000, 1 / 90, 18, 28, 1 / 1440⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨199 / 18000, 1 / 90, 19, 42, 1 / 1440⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  let c20 : PureWindowCell := ⟨199 / 18000, 1 / 90, 20, 82, 197 / 1259520⟩
  have h20 := hW.pure c20 (by simpa [c20] using hlo) (by simpa [c20] using hhi) (by dsimp only [c20]; decide +kernel)
  norm_num [c20, PureWindowCell.trim] at h20
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]

theorem cell002 : Range (1 / 90) (9 / 800) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨1 / 90, 9 / 800, 1, 4, 39 / 13600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨1 / 90, 9 / 800, 7, 6, 1 / 500⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨1 / 90, 9 / 800, 8, 7, 3 / 1600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨1 / 90, 9 / 800, 9, 7, 1 / 595⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨1 / 90, 9 / 800, 10, 8, 1 / 648⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨1 / 90, 9 / 800, 11, 8, 1 / 684⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨1 / 90, 9 / 800, 12, 9, 27 / 20000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨1 / 90, 9 / 800, 13, 10, 9 / 7600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨1 / 90, 9 / 800, 14, 12, 1 / 960⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨1 / 90, 9 / 800, 15, 14, 1 / 1080⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨1 / 90, 9 / 800, 16, 17, 9 / 10000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨1 / 90, 9 / 800, 17, 21, 9 / 12800⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨1 / 90, 9 / 800, 18, 29, 9 / 12800⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨1 / 90, 9 / 800, 19, 44, 9 / 12800⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem cell003 : Range (9 / 800) (163 / 14400) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨9 / 800, 163 / 14400, 1, 4, 2119 / 734400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨9 / 800, 163 / 14400, 7, 6, 19 / 9450⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨9 / 800, 163 / 14400, 8, 7, 163 / 86400⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨9 / 800, 163 / 14400, 9, 7, 179 / 107100⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨9 / 800, 163 / 14400, 10, 8, 349 / 230400⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨9 / 800, 163 / 14400, 11, 9, 47 / 32832⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨9 / 800, 163 / 14400, 12, 9, 163 / 120000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨9 / 800, 163 / 14400, 13, 11, 137 / 118560⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨9 / 800, 163 / 14400, 14, 12, 163 / 163200⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨9 / 800, 163 / 14400, 15, 14, 163 / 180000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨9 / 800, 163 / 14400, 16, 17, 163 / 180000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨9 / 800, 163 / 14400, 17, 23, 163 / 230400⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨9 / 800, 163 / 14400, 18, 31, 163 / 230400⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  let c19 : PureWindowCell := ⟨9 / 800, 163 / 14400, 19, 50, 163 / 230400⟩
  have h19 := hW.pure c19 (by simpa [c19] using hlo) (by simpa [c19] using hhi) (by dsimp only [c19]; decide +kernel)
  norm_num [c19, PureWindowCell.trim] at h19
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem cell004 : Range (163 / 14400) (41 / 3600) := by
  apply ordinary_cell (n := 20) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 19 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 5, W (2 + i) ≤ 4 * 5 * a / 19 + 0 :=
    (hW.group 2 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((5 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 1, 4, 533 / 183600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c7 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 7, 6, 977 / 486000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 8, 7, 41 / 21600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 9, 7, 41 / 24480⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 10, 8, 8831 / 5875200⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 11, 9, 31 / 21888⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 12, 9, 41 / 30000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 13, 11, 41 / 36000⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 14, 12, 41 / 40800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 15, 14, 41 / 45000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 16, 18, 7 / 8000⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 17, 23, 41 / 57600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨163 / 14400, 41 / 3600, 18, 33, 41 / 57600⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

end OrdinaryLowerCells

end Erdos361.Row0
