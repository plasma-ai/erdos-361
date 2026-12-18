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

theorem cell022 : Range (7 / 570) (511 / 41040) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨7 / 570, 511 / 41040, 1, 4, 6643 / 2093040⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨7 / 570, 511 / 41040, 6, 6, 511 / 230850⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 570, 511 / 41040, 7, 6, 52633 / 25214976⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨7 / 570, 511 / 41040, 8, 7, 191 / 101745⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨7 / 570, 511 / 41040, 9, 8, 277 / 164160⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨7 / 570, 511 / 41040, 10, 9, 61 / 38988⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨7 / 570, 511 / 41040, 11, 9, 511 / 342000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨7 / 570, 511 / 41040, 12, 11, 511 / 410400⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨7 / 570, 511 / 41040, 13, 12, 511 / 465120⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨7 / 570, 511 / 41040, 14, 15, 511 / 513000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨7 / 570, 511 / 41040, 15, 19, 3 / 3800⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨7 / 570, 511 / 41040, 16, 26, 511 / 656640⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨7 / 570, 511 / 41040, 17, 40, 511 / 656640⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell023 : Range (511 / 41040) (259 / 20520) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 1, 4, 3367 / 1046520⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 6, 6, 259 / 115425⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 7, 6, 26677 / 12607488⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 8, 7, 1712 / 915705⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 9, 8, 259 / 155952⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 10, 9, 4301 / 2807136⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 11, 9, 259 / 171000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 12, 12, 259 / 218880⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 13, 13, 5239 / 4744224⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 14, 16, 259 / 256500⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 15, 20, 259 / 328320⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 16, 28, 259 / 328320⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨511 / 41040, 259 / 20520, 17, 45, 259 / 328320⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell024 : Range (259 / 20520) (1043 / 82080) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 1, 4, 13559 / 4186080⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 6, 6, 1043 / 461700⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 7, 6, 107429 / 50429952⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 8, 7, 1043 / 558144⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 9, 8, 1043 / 623808⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 10, 9, 1043 / 684000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 11, 9, 83 / 57000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 12, 12, 1043 / 875520⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 13, 13, 1043 / 984960⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 14, 16, 1043 / 1026000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 15, 22, 1043 / 1313280⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨259 / 20520, 1043 / 82080, 16, 31, 1043 / 1313280⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem cell025 : Range (1043 / 82080) (2093 / 164160) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 17 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 1, 4, 27209 / 8372160⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 6, 6, 2093 / 923400⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 7, 7, 2093 / 984960⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 8, 7, 2093 / 1116288⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 9, 8, 2093 / 1247616⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 10, 9, 2093 / 1368000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 11, 10, 13 / 9120⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 12, 12, 2093 / 1751040⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 13, 13, 3119 / 2954880⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 14, 17, 2093 / 2052000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 15, 22, 2093 / 2626560⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨1043 / 82080, 2093 / 164160, 16, 32, 2093 / 2626560⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem cell026 : Range (2093 / 164160) (35 / 2736) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 16 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 4, W (2 + i) ≤ 4 * 4 * a / 19 + 0 :=
    (hW.group 2 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((4 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 1, 4, 455 / 139536⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c6 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 6, 6, 7 / 3078⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 7, 7, 35 / 16416⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 8, 7, 175 / 93024⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 9, 8, 175 / 103968⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 10, 9, 7 / 4560⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 11, 10, 643 / 456000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 12, 12, 35 / 29184⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 13, 13, 6161 / 5909760⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 14, 17, 7 / 6840⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 15, 23, 35 / 43776⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 16, 33, 35 / 43776⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨2093 / 164160, 35 / 2736, 17, 60, 7 / 14592⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell027 : Range (35 / 2736) (1057 / 82080) := by
  apply ordinary_cell (n := 18) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 16 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg2 : ∑ i ∈ Finset.range 3, W (2 + i) ≤ 4 * 3 * a / 19 + 1 / 13680 :=
    (hW.group 2 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((2 : ℕ) : ℝ) * a - (1 + ((3 : ℕ) : ℝ) * a) / 5) ≤ 1 / 13680 from
        max_le (by norm_num) (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg2
  let c1 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 1, 4, 13741 / 4186080⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c5 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 5, 5, 108871 / 42024960⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 6, 6, 1057 / 461700⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 7, 7, 1057 / 492480⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 8, 7, 1057 / 558144⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  let c9 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 9, 8, 1057 / 623808⟩
  have h9 := hW.pure c9 (by simpa [c9] using hlo) (by simpa [c9] using hhi) (by dsimp only [c9]; decide +kernel)
  norm_num [c9, PureWindowCell.trim] at h9
  let c10 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 10, 9, 1057 / 684000⟩
  have h10 := hW.pure c10 (by simpa [c10] using hlo) (by simpa [c10] using hhi) (by dsimp only [c10]; decide +kernel)
  norm_num [c10, PureWindowCell.trim] at h10
  let c11 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 11, 10, 53 / 38000⟩
  have h11 := hW.pure c11 (by simpa [c11] using hlo) (by simpa [c11] using hhi) (by dsimp only [c11]; decide +kernel)
  norm_num [c11, PureWindowCell.trim] at h11
  let c12 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 12, 12, 1057 / 875520⟩
  have h12 := hW.pure c12 (by simpa [c12] using hlo) (by simpa [c12] using hhi) (by dsimp only [c12]; decide +kernel)
  norm_num [c12, PureWindowCell.trim] at h12
  let c13 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 13, 14, 1057 / 1026000⟩
  have h13 := hW.pure c13 (by simpa [c13] using hlo) (by simpa [c13] using hhi) (by dsimp only [c13]; decide +kernel)
  norm_num [c13, PureWindowCell.trim] at h13
  let c14 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 14, 17, 347 / 342000⟩
  have h14 := hW.pure c14 (by simpa [c14] using hlo) (by simpa [c14] using hhi) (by dsimp only [c14]; decide +kernel)
  norm_num [c14, PureWindowCell.trim] at h14
  let c15 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 15, 23, 1057 / 1313280⟩
  have h15 := hW.pure c15 (by simpa [c15] using hlo) (by simpa [c15] using hhi) (by dsimp only [c15]; decide +kernel)
  norm_num [c15, PureWindowCell.trim] at h15
  let c16 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 16, 34, 1057 / 1313280⟩
  have h16 := hW.pure c16 (by simpa [c16] using hlo) (by simpa [c16] using hhi) (by dsimp only [c16]; decide +kernel)
  norm_num [c16, PureWindowCell.trim] at h16
  let c17 : PureWindowCell := ⟨35 / 2736, 1057 / 82080, 17, 62, 7 / 18240⟩
  have h17 := hW.pure c17 (by simpa [c17] using hlo) (by simpa [c17] using hhi) (by dsimp only [c17]; decide +kernel)
  norm_num [c17, PureWindowCell.trim] at h17
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg2, h1, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

end OrdinaryLowerCells

end Erdos361.Row0
