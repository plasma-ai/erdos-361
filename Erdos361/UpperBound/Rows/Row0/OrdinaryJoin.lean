module

public import Erdos361.UpperBound.Rows.Row0.OrdinaryCells
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
import Mathlib.Tactic.NormNum

/-! # Ordinary window cells for the remaining central ranges -/

@[expose] public section

namespace Erdos361.Row0

open Row0Ranges (Range)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace OrdinaryJoinCells

theorem cell000 : Range (1 / 42) (997 / 40000) := by
  apply ordinary_cell (n := 9) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 6 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 2, W (1 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 1 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c3 : PureWindowCell := ⟨1 / 42, 997 / 40000, 3, 6, 6791 / 1620000⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨1 / 42, 997 / 40000, 4, 7, 515449 / 143360000⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨1 / 42, 997 / 40000, 5, 8, 515449 / 163840000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨1 / 42, 997 / 40000, 6, 11, 997 / 400000⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨1 / 42, 997 / 40000, 7, 14, 41 / 21000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨1 / 42, 997 / 40000, 8, 21, 997 / 640000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h3, h4, h5, h6, h7, h8]

theorem cell001 : Range (997 / 40000) (7 / 270) := by
  apply ordinary_cell (n := 9) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 6 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 2, W (1 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 1 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c3 : PureWindowCell := ⟨997 / 40000, 7 / 270, 3, 6, 721 / 165888⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨997 / 40000, 7 / 270, 4, 7, 517 / 138240⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨997 / 40000, 7 / 270, 5, 9, 3009 / 1000000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨997 / 40000, 7 / 270, 6, 12, 49 / 21600⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨997 / 40000, 7 / 270, 7, 17, 7 / 4104⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  let c8 : PureWindowCell := ⟨997 / 40000, 7 / 270, 8, 28, 1081 / 960000⟩
  have h8 := hW.pure c8 (by simpa [c8] using hlo) (by simpa [c8] using hhi) (by dsimp only [c8]; decide +kernel)
  norm_num [c8, PureWindowCell.trim] at h8
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h3, h4, h5, h6, h7, h8]

theorem cell002 : Range (7 / 270) (27 / 1000) := by
  apply ordinary_cell (n := 9) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 6 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  have hg1 : ∑ i ∈ Finset.range 2, W (1 + i) ≤ 4 * 2 * a / 19 + 0 :=
    (hW.group 1 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)).trans
      (add_le_add le_rfl (show max 0 (7 / 30 - ((1 : ℕ) : ℝ) * a - (1 + ((2 : ℕ) : ℝ) * a) / 5) ≤ 0 from
        max_le le_rfl (by norm_num; linarith only [hlo])))
  norm_num [Finset.sum_range_succ] at hg1
  let c3 : PureWindowCell := ⟨7 / 270, 27 / 1000, 3, 6, 927 / 204800⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨7 / 270, 27 / 1000, 4, 7, 13959 / 3584000⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  let c5 : PureWindowCell := ⟨7 / 270, 27 / 1000, 5, 9, 1557 / 512000⟩
  have h5 := hW.pure c5 (by simpa [c5] using hlo) (by simpa [c5] using hhi) (by dsimp only [c5]; decide +kernel)
  norm_num [c5, PureWindowCell.trim] at h5
  let c6 : PureWindowCell := ⟨7 / 270, 27 / 1000, 6, 13, 27 / 12500⟩
  have h6 := hW.pure c6 (by simpa [c6] using hlo) (by simpa [c6] using hhi) (by dsimp only [c6]; decide +kernel)
  norm_num [c6, PureWindowCell.trim] at h6
  let c7 : PureWindowCell := ⟨7 / 270, 27 / 1000, 7, 18, 27 / 16000⟩
  have h7 := hW.pure c7 (by simpa [c7] using hlo) (by simpa [c7] using hhi) (by dsimp only [c7]; decide +kernel)
  norm_num [c7, PureWindowCell.trim] at h7
  have h8 : W 8 ≤ 0 := (hW.site 8).trans (max_le le_rfl (by norm_num; linarith only [hlo]))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, hg1, h3, h4, h5, h6, h7, h8]

theorem cell003 : Range (1 / 24) (61 / 1440) := by
  apply ordinary_cell (n := 5) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 3 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨1 / 24, 61 / 1440, 1, 5, 73 / 8550⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨1 / 24, 61 / 1440, 2, 6, 6283 / 884736⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨1 / 24, 61 / 1440, 3, 9, 10553 / 2211840⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨1 / 24, 61 / 1440, 4, 15, 427 / 147456⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4]

theorem cell004 : Range (61 / 1440) (31 / 720) := by
  apply ordinary_cell (n := 5) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 3 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨61 / 1440, 31 / 720, 1, 5, 179 / 20520⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨61 / 1440, 31 / 720, 2, 7, 233 / 36720⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨61 / 1440, 31 / 720, 3, 9, 31 / 6080⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨61 / 1440, 31 / 720, 4, 16, 1085 / 393216⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4]

theorem cell005 : Range (31 / 720) (2 / 45) := by
  apply ordinary_cell (n := 5) (by norm_num) (by norm_num) (by norm_num)
  intro a W hlo hhi hW
  have hm := hW.mixed 3 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hm
  let c1 : PureWindowCell := ⟨31 / 720, 2 / 45, 1, 5, 23 / 2565⟩
  have h1 := hW.pure c1 (by simpa [c1] using hlo) (by simpa [c1] using hhi) (by dsimp only [c1]; decide +kernel)
  norm_num [c1, PureWindowCell.trim] at h1
  let c2 : PureWindowCell := ⟨31 / 720, 2 / 45, 2, 7, 1 / 153⟩
  have h2 := hW.pure c2 (by simpa [c2] using hlo) (by simpa [c2] using hhi) (by dsimp only [c2]; decide +kernel)
  norm_num [c2, PureWindowCell.trim] at h2
  let c3 : PureWindowCell := ⟨31 / 720, 2 / 45, 3, 10, 13 / 2835⟩
  have h3 := hW.pure c3 (by simpa [c3] using hlo) (by simpa [c3] using hhi) (by dsimp only [c3]; decide +kernel)
  norm_num [c3, PureWindowCell.trim] at h3
  let c4 : PureWindowCell := ⟨31 / 720, 2 / 45, 4, 17, 31 / 11520⟩
  have h4 := hW.pure c4 (by simpa [c4] using hlo) (by simpa [c4] using hhi) (by dsimp only [c4]; decide +kernel)
  norm_num [c4, PureWindowCell.trim] at h4
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add]
  linarith only [hlo, hhi, hm, h1, h2, h3, h4]

end OrdinaryJoinCells

open OrdinaryJoinCells

theorem ordinaryBridge : Range (1 / 42) (27 / 1000) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (997 / 40000) with h | h
  · exact ⟨_, _, hlo, h, cell000⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 270) with h | h
  · exact ⟨_, _, hlo, h, cell001⟩
  replace hlo := h.le
  exact ⟨_, _, hlo, hhi, cell002⟩

theorem ordinaryUpper : Range (1 / 24) (2 / 45) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (61 / 1440) with h | h
  · exact ⟨_, _, hlo, h, cell003⟩
  replace hlo := h.le
  rcases le_or_gt a (31 / 720) with h | h
  · exact ⟨_, _, hlo, h, cell004⟩
  replace hlo := h.le
  exact ⟨_, _, hlo, hhi, cell005⟩

end Erdos361.Row0
