module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell04
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter five, cell 4 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFive4

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4150851 * a / 1329640 - 48877 * p / 33241 - 12633 * w / 66482 + 30631 / 71596) +
      (14068 / 166205) * max 0 (-55 * a / 12 - 2 * w + 47 / 84) +
      (64863 / 166205) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (50547 / 166205) * max 0 (-41 * a / 12 + 9 / 28) +
      (14068 / 166205) * max 0 (-41 * a / 96 + 9 / 224) +
      (14068 / 166205) * max 0 (41 * a / 12 - 9 / 28)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-83977 * a / 46 - 16777 * p / 23 + w / 8 + 924207 / 5152)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-83977 * a / 46 - 16777 * p / 23 + w / 8 + 924207 / 5152)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_6
  exact hbound.trans_lt hcost

end FinalLeftFive4

open FinalLeftFive4

theorem o2_left_five_cell_4 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    (_hsplit4 : ∀ L : ℝ, T7.SlopeUpTo P (5 / 18) L ∨ T7.DenseBelow P (5 / 18) L)
    : P (37 / 84) < 3 / 28 := by
  rcases hsplit (2 * a) with hLthree0 | hDthree0
  · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
    · rcases hsplit (6 / 25) with hLthree2 | hDthree2
      · rcases hsplit (3 * a) with hLthree3 | hDthree3
        · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
          · exact left_five_leaf_6 rows hlo hhi gates hLthree4
          · exact left_five_leaf_5 rows hlo hhi gates hLthree3 hDthree4
        · exact left_five_leaf_4 rows hlo hhi gates hLthree2 hDthree3
      · exact left_five_leaf_3 rows hlo hhi gates hLthree1 hDthree2
    · exact left_five_leaf_2 rows hlo hhi gates hLthree0 hDthree1
  · exact left_five_leaf_1 rows hlo hhi gates hDthree0

end Erdos361.Reciprocal
