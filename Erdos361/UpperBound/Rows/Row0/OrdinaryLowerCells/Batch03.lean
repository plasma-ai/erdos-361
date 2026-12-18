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

theorem cell016 : Range (721 / 60800) (217 / 18240) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 59 / 456000 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 59 / 456000 from
        max_le (by norm_num) (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 1, 4, 2821 / 930240⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 6, 6, 217 / 102600⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 7, 6, 22351 / 11206656⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 8, 7, 217 / 109440⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 9, 7, 217 / 124032⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 10, 8, 217 / 138624⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 11, 9, 217 / 152000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 12, 10, 191 / 152000⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 13, 12, 217 / 194560⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 14, 14, 4853 / 4924800⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 15, 17, 217 / 228000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 16, 22, 217 / 291840⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 17, 30, 217 / 291840⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨721 / 60800, 217 / 18240, 18, 49, 217 / 291840⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell017 : Range (217 / 18240) (91 / 7600) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 1 / 45600 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 1 / 45600 from
        max_le (by norm_num) (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 1, 4, 1183 / 387600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 6, 6, 91 / 42750⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 7, 6, 9373 / 4669440⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 8, 7, 91 / 45600⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 9, 8, 91 / 54720⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 10, 8, 91 / 57760⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 11, 9, 273 / 190000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 12, 10, 91 / 72200⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 13, 12, 131 / 116736⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 14, 14, 479 / 492480⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 15, 17, 91 / 95000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 16, 22, 91 / 121600⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨217 / 18240, 91 / 7600, 17, 31, 91 / 121600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell018 : Range (91 / 7600) (1099 / 91200) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 1, 4, 14287 / 4651200⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 6, 6, 1099 / 513000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 7, 6, 113197 / 56033280⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 8, 7, 1099 / 547200⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 9, 8, 1099 / 656640⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 10, 8, 1099 / 693120⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 11, 9, 1099 / 760000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 12, 10, 1099 / 866400⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 13, 12, 1099 / 1033600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 14, 14, 1099 / 1140000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 15, 17, 137 / 142500⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 16, 23, 1099 / 1459200⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨91 / 7600, 1099 / 91200, 17, 32, 1099 / 1459200⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell019 : Range (1099 / 91200) (553 / 45600) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 18 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 1, 4, 7189 / 2325600⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 6, 6, 553 / 256500⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 7, 6, 56959 / 28016640⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 8, 7, 131 / 65664⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 9, 8, 553 / 328320⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 10, 8, 553 / 346560⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 11, 9, 553 / 380000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 12, 10, 56857 / 45052800⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 13, 12, 553 / 516800⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 14, 14, 553 / 570000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 15, 18, 349 / 380000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 16, 23, 553 / 729600⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨1099 / 91200, 553 / 45600, 17, 34, 553 / 729600⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell020 : Range (553 / 45600) (371 / 30400) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 16 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 1, 4, 4823 / 1550400⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 6, 6, 371 / 171000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 7, 6, 38213 / 18677760⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 8, 7, 317 / 164160⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 9, 8, 371 / 218880⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 10, 9, 1657 / 1039680⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 11, 9, 1113 / 760000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 12, 11, 28019 / 22526400⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 13, 12, 1113 / 1033600⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 14, 14, 371 / 380000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 15, 18, 499 / 570000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 16, 24, 371 / 486400⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 17, 36, 371 / 486400⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨553 / 45600, 371 / 30400, 18, 66, 7 / 19200⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem cell021 : Range (371 / 30400) (7 / 570) := by
  apply ordinary_cell (n := 19) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨371 / 30400, 7 / 570, 1, 4, 91 / 29070⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨371 / 30400, 7 / 570, 6, 6, 28 / 12825⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨371 / 30400, 7 / 570, 7, 6, 721 / 350208⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨371 / 30400, 7 / 570, 8, 7, 863 / 456000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨371 / 30400, 7 / 570, 9, 8, 3349 / 1969920⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨371 / 30400, 7 / 570, 10, 9, 9851 / 6238080⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨371 / 30400, 7 / 570, 11, 9, 7 / 4750⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨371 / 30400, 7 / 570, 12, 11, 7 / 5700⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨371 / 30400, 7 / 570, 13, 12, 7 / 6460⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨371 / 30400, 7 / 570, 14, 15, 7 / 7125⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨371 / 30400, 7 / 570, 15, 19, 949 / 1140000⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨371 / 30400, 7 / 570, 16, 25, 7 / 9120⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨371 / 30400, 7 / 570, 17, 38, 7 / 9120⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  let c18 : PureWindowCell := ⟨371 / 30400, 7 / 570, 18, 74, 4081 / 21596160⟩
  have h18 := hW.pure c18 (by simpa [c18] using hlo) (by simpa [c18] using hhi) (by dsimp only [c18]; decide +kernel)
  norm_num [c18, PureWindowCell.trim] at h18
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

end OrdinaryLowerCells

end Erdos361.Row0
