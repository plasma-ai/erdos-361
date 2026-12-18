module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell05
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 5 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour5

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2291081 * a / 2519496 - 118455 * p / 34993 + 4827 * w / 9998 + 1013699 /
      5038992) +
      (48469 / 34993) * max 0 (-7 * a / 12 + 37 / 672) +
      (55861 / 104979) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (1366 / 14997) * max 0 (-14 * a / 3 + 37 / 84) +
      (20432 / 104979) * max 0 (-26 * a / 3 - w + 37 / 42)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (43778242 * a / 92163 - 419425 * p / 991 + 3817886 * w / 30721 - 8908921 / 184326)
      +
      (840832 / 991) * max 0 (-7 * a / 12 + 37 / 672) +
      (420416 / 991) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (14182115 * a / 95136 - 419425 * p / 991 + 3161685 * w / 31712 - 199165067 /
      12431104) +
      (25430567 / 55496) * max 0 (-7 * a / 12 + 37 / 672) +
      (420416 / 991) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (27935507296 * a / 67895499 - 9634780135 * p / 22631833 + 2886307415 * w /
      22631833 - 80866145099 / 1901073972) +
      (19314823936 / 22631833) * max 0 (-7 * a / 12 + 37 / 672) +
      (4051676928 / 22631833) * max 0 (-55 * a / 96 - w / 4 + 47 / 672) +
      (9657411968 / 22631833) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (3201641641 * a / 5921172 - 1469618615 * p / 3454017 + 530556991 * w / 3947448 -
      128055907981 / 2321099424) +
      (863919592 / 1151339) * max 0 (-7 * a / 12 + 37 / 672) +
      (559343072 / 3454017) * max 0 (-55 * a / 96 - w / 4 + 47 / 672) +
      (1473072632 / 3454017) * max 0 (-41 * a / 32 + 27 / 224) +
      (304576520 / 1151339) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (7127487259 * a / 21392082 - 506688940 * p / 1188449 + 101337788 * w / 1188449 -
      8648390083 / 266212576) +
      (507877389 / 1188449) * max 0 (-7 * a / 12 + 37 / 672) +
      (266437652 / 3565347) * max 0 (41 * a / 12 - 9 / 28) +
      (4659656492 / 10696041) * max 0 (-41 * a / 32 + 27 / 224) +
      (710552965 / 10696041) * max 0 (-3 * a / 4 + 9 * w / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_6
  exact hbound.trans_lt hcost

end FinalLeftFour5

open FinalLeftFour5

theorem o2_left_four_cell_5 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  rcases hsplit (2 * a) with hLthree0 | hDthree0
  · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
    · rcases hsplit (6 / 25) with hLthree2 | hDthree2
      · rcases hsplit (3 * a) with hLthree3 | hDthree3
        · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
          · exact left_four_leaf_6 rows hlo hhi gates hLthree4
          · exact left_four_leaf_5 rows hlo hhi gates hLthree3 hDthree4
        · exact left_four_leaf_4 rows hlo hhi gates hLthree2 hDthree3
      · exact left_four_leaf_3 rows hlo hhi gates hLthree1 hDthree2
    · exact left_four_leaf_2 rows hlo hhi gates hLthree0 hDthree1
  · exact left_four_leaf_1 rows hlo hhi gates hDthree0

end Erdos361.Reciprocal
