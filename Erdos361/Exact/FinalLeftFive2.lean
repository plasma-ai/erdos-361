module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves2
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves3
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves4
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves5
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves6
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02.Leaves7
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter five, cell 2 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFive2

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (25764127 * a / 96399894 - 1294761 * w / 16066649 + 232518455 / 2699197032) +
      (1866248 / 16066649) * max 0 (-65 * a / 12 + w + 37 / 84) +
      (20985 / 16066649) * max 0 (-43 * a / 4 + 1) +
      (24976 / 945097) * max 0 (6 * a - 47 / 84) +
      (933124 / 16066649) * max 0 (35 * a / 4 + w - 37 / 42)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (49 * a / 16 + 3 * w / 8 - 23 / 112) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-14711 * a / 19808 - 167 * w / 2476 + 74429 / 415968) +
      (313 / 619) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (313 / 619) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (1865 * a / 3336 - 27 * p / 1112 + 1749 * w / 8896 + 5247 / 124544)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5 * a / 16 - 5 * p / 8 - 5 * w / 64 + 397 / 2688) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5 * a / 16 - 5 * p / 8 - 5 * w / 64 + 397 / 2688) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (14100077 * a / 96399894 + 1504611 * w / 16066649 + 232518455 / 2699197032) +
      (20985 / 16066649) * max 0 (-43 * a / 4 + 1) +
      (24976 / 945097) * max 0 (6 * a - 47 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (44521 * a / 33500 - 3237 * w / 6700 + 26051 / 1876000) +
      (6474 / 8375) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (44521 * a / 33500 - 3237 * w / 6700 + 26051 / 1876000) +
      (6474 / 8375) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (1301 * a / 2304 - 3479 * w / 13184 + 328187 / 4614400) +
      (7 / 16) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (1 / 8) * max 0 (-9 * a / 4 - 9 * w / 8 + 57 / 200) +
      (5 / 16) * max 0 (-9 * a / 4 + 47 / 224) +
      (7 / 16) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (12331 * a / 55680 - 11 * p / 290 + 33 * w / 2320 + 83611 / 974400) +
      (1683 / 23200) * max 0 (-245 * a / 108 + 40 / 189)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-71 * a / 404 + 535 * w / 1616 + 13535 / 135744) +
      (515 / 606) * max 0 (-23 * a / 16 - 9 * w / 8 + 47 / 224) +
      (515 / 606) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4633 * a / 9696 - 475 * w / 1616 + 23029 / 135744) +
      (515 / 606) * max 0 (-23 * a / 16 - 9 * w / 8 + 47 / 224) +
      (1) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (515 / 606) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_14 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_15 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_16 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_17 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_18 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_19 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : (a + 3 * w / 16 - 47 / 448) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_20 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_21 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_22 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_23 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_24 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_25 (_rows : O2LeftRows P a p w)
    (_hlo : 93 / 1000 ≤ a) (_hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : (-2 * a / 3 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, _hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_26 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-474061 * a / 509568 - 132305 * p / 191088 + 17751 * w / 42464 + 4929325 /
      28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_26
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_27 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_27
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_28 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_28
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_29 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5235 * a / 73088 - p / 8 - 1261 * w / 36544 + 37157 / 319760)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_29
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_30 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-181439 * a / 2 - 181439 * p - 181439 * w / 8 + 2721385 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_30
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_31 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (9 * a / 4 - 5 / 48)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_31
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_32 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-261 * a / 844 - 135 * w / 211 + 12595 / 70896)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_32
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_33 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-474061 * a / 509568 - 132305 * p / 191088 + 17751 * w / 42464 + 4929325 /
      28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_33
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_34 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_34
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_35 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_35
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_36 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-54885643201944665584015619 * a / 1490092131597901501562 -
      27442449077939433316632419 * p / 745046065798950750781 + 82330327418081495752900381 * w /
      5960368526391606006248 + 493984199646686371369654629 / 166890318738964968174944)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_36
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_37 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-30913324707828489413514572 * a / 16058643716082897987521 -
      37057353906121207899838519 * p / 16058643716082897987521 + 43748408899482721220996203 * w /
      64234574864331591950084 + 289816243137378726697622815 / 1798568096201284574602352)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_37
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_38 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-54885643201944665584015619 * a / 1490092131597901501562 -
      27442449077939433316632419 * p / 745046065798950750781 + 82330327418081495752900381 * w /
      5960368526391606006248 + 493984199646686371369654629 / 166890318738964968174944)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_38
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_39 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-54885643201944665584015619 * a / 1490092131597901501562 -
      27442449077939433316632419 * p / 745046065798950750781 + 82330327418081495752900381 * w /
      5960368526391606006248 + 493984199646686371369654629 / 166890318738964968174944)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_39
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_40 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-474061 * a / 509568 - 132305 * p / 191088 + 17751 * w / 42464 + 4929325 /
      28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_40
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_41 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_41
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_42 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_42
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_43 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1811377202050689 * a / 7927253564533936 - 6885149917770033 * p /
      87199789209873296 + 3610964866032699 * w / 15854507129067872 + 6605334087032060489 /
      58598258349034854912)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_43
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_44 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-333229043120626195778202349 * a / 159545990757733372791382 -
      199731904632046839785427349 * p / 79772995378866686395691 + 471567991767616233066640451 * w /
      638183963030933491165528 + 3123938971300992217660759835 / 17869150964866137752634784)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_44
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_45 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-65 * a / 992 - 65 * p / 496 - 65 * w / 3968 + 19069 / 166656)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_45
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_46 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-65 * a / 992 - 65 * p / 496 - 65 * w / 3968 + 19069 / 166656)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_46
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_47 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-133873 * a / 47772 - 132305 * p / 191088 + 21689 * w / 191088 + 47236997 /
      128411136)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_47
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_48 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_48
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_49 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_49
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_50 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (13195 * a / 104192 + 6825 * w / 26048 + 166975 / 2188032)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_50
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_51 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2822423 * a / 3874 - 5753743 * p / 1937 + 18505457 * w / 15496 + 762045 / 33376)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_51
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_52 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (24664003755625 * a / 461493323898626 - 124024704599705 * w / 1845973295594504 +
      8150786500033057 / 77530878414969168)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_52
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_53 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : 0 ≤ (a + w / 2 - 19 / 150))
    (_hc4 : (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 / 352429505) ≤ 0)
    (_hc5 : (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 / 825289658) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (24664003755625 * a / 461493323898626 - 124024704599705 * w / 1845973295594504 +
      8150786500033057 / 77530878414969168)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_53
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_54 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1766801 * a / 4586112 - 132305 * p / 191088 - 134329 * w / 382176 + 4929325 /
      28535808) +
      (132305 / 191088) * max 0 (-9 * a / 4 - 3 * w / 8 + 79 / 336) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (36761 / 95544) * max 0 (-17 * a / 12 + 2 * w) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_54
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_55 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_55
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_56 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_56
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_57 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4841 * a / 16128 - 287 * p / 288 - 2459 * w / 16128 + 75317 / 483840) +
      (1 / 8) * max 0 (-17 * a / 32 + 3 * w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_57
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_58 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-331739 * a / 122 - 151139 * p / 61 + 100861 * w / 488 + 3672357 / 13664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_58
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_59 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (1027 * a / 2832 - 13 * p / 36 - 689 * w / 5664 + 113 / 1344) +
      (182 / 177) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_59
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_60 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (_hc3 : (a + w / 2 - 19 / 150) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (13 * a / 72 - 13 * p / 36 + 13 * w / 96 + 113 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_60
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_61 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5101621 * a / 4586112 - 132305 * p / 191088 - 389557 * w / 509568 + 68823745 /
      256822272) +
      (29305 / 191088) * max 0 (14 * a + 2 * w - 121 / 84) +
      (29305 / 191088) * max 0 (-65 * a / 12 + w + 37 / 84) +
      (68609 / 191088) * max 0 (-7 * a / 8 - w / 8 + 121 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_61
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_62 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_62
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_63 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (21 * a / 5 - 9 * p / 5 + 21 * w / 20 - 281 / 840)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_63
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_64 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-115123 * a / 26 - 57555 * p / 13 + 172717 * w / 104 + 1036341 / 2912)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_64
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_65 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2660801 * a / 3438 - 287649 * p / 191 + 863711 * w / 1528 + 6683045 / 128352)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_65
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_66 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-115123 * a / 26 - 57555 * p / 13 + 172717 * w / 104 + 1036341 / 2912) +
      (16352 / 13) * max 0 (-103 * a / 32 - 9 * w / 8 + 3 / 8) +
      (16352 / 13) * max 0 (103 * a / 12 + 3 * w - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_66
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_67 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a - w / 10 + 1 / 10) ≤ 0)
    (_hc1 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (_hc2 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-115123 * a / 26 - 57555 * p / 13 + 172717 * w / 104 + 1036341 / 2912) +
      (16352 / 13) * max 0 (-103 * a / 32 - 9 * w / 8 + 3 / 8) +
      (16352 / 13) * max 0 (103 * a / 12 + 3 * w - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell02.left_five_leaf_67
  exact hbound.trans_lt hcost

end FinalLeftFive2

open FinalLeftFive2

theorem o2_left_five_cell_2 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    (hsplit4 : ∀ L : ℝ, T7.SlopeUpTo P (5 / 18) L ∨ T7.DenseBelow P (5 / 18) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a - w / 10 + 1 / 10)
  · by_cases hcut1 : 0 ≤ (-2 * a / 3 + w)
    · by_cases hcut2 : 0 ≤ (a + 3 * w / 16 - 47 / 448)
      · by_cases hcut3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103)
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_five_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree4
                  · exact left_five_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree3
                      hDthree4
                · exact left_five_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree2
                    hDthree3
              · exact left_five_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree1 hDthree2
            · exact left_five_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hLthree0 hDthree1
          · exact left_five_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hcut3 hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_five_leaf_13 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hLthree4
                  · exact left_five_leaf_12 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_11 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hLthree2 hDthree3 hLfour0
                  · exact left_five_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt
                      (lt_of_not_ge hcut3)) hLthree2 hDthree3 hDfour0
              · exact left_five_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                  hcut3)) hLthree1 hDthree2
            · exact left_five_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
                hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 (le_of_lt (lt_of_not_ge
              hcut3)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_five_leaf_19 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree4
                · exact left_five_leaf_18 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hLthree3 hDthree4
              · exact left_five_leaf_17 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hLthree2 hDthree3
            · exact left_five_leaf_16 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hLthree1 hDthree2
          · exact left_five_leaf_15 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
              hLthree0 hDthree1
        · exact left_five_leaf_14 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
            hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_five_leaf_25 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact left_five_leaf_24 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · exact left_five_leaf_23 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree2 hDthree3
          · exact left_five_leaf_22 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
              hLthree1 hDthree2
        · exact left_five_leaf_21 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact left_five_leaf_20 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · by_cases hcut1 : 0 ≤ (29 * a / 60 + w - 47 / 420)
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_five_leaf_32 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree4
              · exact left_five_leaf_31 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree3 hDthree4
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_30 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree2 hDthree3 hLfour0
              · exact left_five_leaf_29 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree2 hDthree3 hDfour0
          · exact left_five_leaf_28 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
              hLthree1 hDthree2
        · exact left_five_leaf_27 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree0
            hDthree1
      · exact left_five_leaf_26 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hDthree0
    · by_cases hcut2 : 0 ≤ (a + 30 * w / 43 - 6 / 43)
      · by_cases hcut3 : 0 ≤ (a + w / 2 - 19 / 150)
        · by_cases hcut4 : 0 ≤ (a + 492887 * p / 1426381 - 9748762 * w / 9780591 - 10990819 /
            352429505)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · exact left_five_leaf_39 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree4
                    · exact left_five_leaf_38 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_37 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_36 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree2 hDthree3 hDfour0
                · exact left_five_leaf_35 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree1 hDthree2
              · exact left_five_leaf_34 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hLthree0 hDthree1
            · exact left_five_leaf_33 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hcut2 hcut3 hcut4 hDthree0
          · by_cases hcut5 : 0 ≤ (a + 492887 * p / 1426381 - 6731237 * w / 6753214 - 25668057 /
              825289658)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_five_leaf_46 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) hcut5 hLthree4
                      · exact left_five_leaf_45 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) hcut5 hLthree3 hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_44 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) hcut5 hLthree2 hDthree3 hLfour0
                      · exact left_five_leaf_43 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) hcut5 hLthree2 hDthree3 hDfour0
                  · exact left_five_leaf_42 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4))
                      hcut5 hLthree1 hDthree2
                · exact left_five_leaf_41 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4))
                    hcut5 hLthree0 hDthree1
              · exact left_five_leaf_40 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hcut5 hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · exact left_five_leaf_53 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hLthree4
                      · exact left_five_leaf_52 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hLthree3 hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_51 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3 hLfour0
                      · exact left_five_leaf_50 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge
                          hcut4)) (le_of_lt (lt_of_not_ge hcut5)) hLthree2 hDthree3 hDfour0
                  · exact left_five_leaf_49 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4))
                      (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                · exact left_five_leaf_48 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4))
                    (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact left_five_leaf_47 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) (le_of_lt
                  (lt_of_not_ge hcut5)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_five_leaf_60 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree4
                  · exact left_five_leaf_59 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree3
                      hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_58 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2
                      hDthree3 hLfour0
                  · exact left_five_leaf_57 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2
                      hDthree3 hDfour0
              · exact left_five_leaf_56 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2
            · exact left_five_leaf_55 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_54 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
              (lt_of_not_ge hcut1)) hcut2 (le_of_lt (lt_of_not_ge hcut3)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_five_leaf_67 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree4
                · exact left_five_leaf_66 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree3
                    hDthree4
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_65 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree2
                    hDthree3 hLfour0
                · exact left_five_leaf_64 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree2
                    hDthree3 hDfour0
            · exact left_five_leaf_63 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2
          · exact left_five_leaf_62 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
              (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact left_five_leaf_61 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
            (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hDthree0

end Erdos361.Reciprocal
