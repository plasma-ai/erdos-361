module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell03
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter five, cell 3 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFive3

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2481315 * a / 2314384 - 311738 * p / 433947 - 187489 * w / 433947 + 35305625 /
      145806192) +
      (6120 / 144649) * max 0 (55 * a / 12 + 2 * w - 47 / 84) +
      (1 / 3) * max 0 (10 * a / 3 + 2 * w - 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8397 * a - 8399 * p + 12599 * w / 4 + 75581 / 112) +
      (1) * max 0 (-4 * a + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8401 * a - 8399 * p + 12599 * w / 4 + 75623 / 112)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8401 * a - 8399 * p + 12599 * w / 4 + 75623 / 112)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-11901 * a - 8399 * p + 4199 * w / 4 + 127423 / 112) +
      (8400) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-11901 * a - 8399 * p + 4199 * w / 4 + 127423 / 112) +
      (8400) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_five_leaf_6
  exact hbound.trans_lt hcost

end FinalLeftFive3

open FinalLeftFive3

theorem o2_left_five_cell_3 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500)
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
