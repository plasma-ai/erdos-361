module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell06
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 6 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour6

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-37287 * a / 3808 - 4105 * p / 816 + 6499 * w / 5712 + 434795 / 426496)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (601305 * a / 2722 - 425615 * p / 1361 + 1282289 * w / 10888 - 7688295 / 304864)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-178875 * a / 337 - 104725 * p / 337 + 20945 * w / 337 + 1859513 / 37744)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-178875 * a / 337 - 104725 * p / 337 + 20945 * w / 337 + 1859513 / 37744)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (601305 * a / 2722 - 425615 * p / 1361 + 1282289 * w / 10888 - 7688295 / 304864)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (601305 * a / 2722 - 425615 * p / 1361 + 1282289 * w / 10888 - 7688295 / 304864)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.left_four_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_7 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_8 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_9 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_10 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_11 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_12 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (8 * a / 15 + w - 47 / 420))
    (_hc1 : (-a - 12 * w / 119 + 12 / 119) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_13 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_14 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_15 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_16 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_17 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_18 (_rows : O2LeftRows P a p w)
    (_hlo : 189 / 2000 ≤ a) (_hhi : a ≤ 59 / 624) (gates : O2LeftGates 4 a p w)
    (_hc0 : (8 * a / 15 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0]

end FinalLeftFour6

open FinalLeftFour6

theorem o2_left_four_cell_6 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 189 / 2000 ≤ a) (hhi : a ≤ 59 / 624)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (8 * a / 15 + w - 47 / 420)
  · by_cases hcut1 : 0 ≤ (-a - 12 * w / 119 + 12 / 119)
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_6 rows hlo hhi gates hcut0 hcut1 hLthree4
              · exact left_four_leaf_5 rows hlo hhi gates hcut0 hcut1 hLthree3 hDthree4
            · exact left_four_leaf_4 rows hlo hhi gates hcut0 hcut1 hLthree2 hDthree3
          · exact left_four_leaf_3 rows hlo hhi gates hcut0 hcut1 hLthree1 hDthree2
        · exact left_four_leaf_2 rows hlo hhi gates hcut0 hcut1 hLthree0 hDthree1
      · exact left_four_leaf_1 rows hlo hhi gates hcut0 hcut1 hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_four_leaf_12 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact left_four_leaf_11 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact left_four_leaf_10 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree2 hDthree3
          · exact left_four_leaf_9 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree1
              hDthree2
        · exact left_four_leaf_8 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact left_four_leaf_7 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (3 * a) with hLthree3 | hDthree3
          · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
            · exact left_four_leaf_18 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree4
            · exact left_four_leaf_17 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree3
                hDthree4
          · exact left_four_leaf_16 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree2
              hDthree3
        · exact left_four_leaf_15 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree1
            hDthree2
      · exact left_four_leaf_14 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hLthree0 hDthree1
    · exact left_four_leaf_13 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hDthree0

end Erdos361.Reciprocal
