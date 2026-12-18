module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell04.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell04.Leaves2
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 4 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour4

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-391 * a / 120 - 41 * p / 45 + 2 * w / 45 + 527 / 1260) +
      (276613 / 5477625) * max 0 (95 * a / 12 + 4 * w - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-67201239 * a / 142558 - 33564980 * p / 71279 + 12622507 * w / 71279 + 606094173
      / 15966496)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-187009162815 * a / 248862404 - 2582015 * p / 5483 + 4937578666 * w / 62215601 +
      70257403603 / 995449616) +
      (5383995432 / 62215601) * max 0 (103 * a / 32 + 9 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2708717572663 * a / 3695388476 - 33564980 * p / 71279 + 58139179921 * w /
      923847119 + 14464484263429 / 206941754656) +
      (421844533224 / 923847119) * max 0 (55 * a / 96 + w / 4 - 47 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4860545957485 * a / 6470422504 - 33564980 * p / 71279 + 128263473899 * w /
      1617605626 + 260881102983 / 3697384288) +
      (70307422204 / 808802813) * max 0 (103 * a / 32 + 9 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7155000 * a / 8839 - 4195825 * p / 8839 + 839165 * w / 8839 + 9290467 / 123746)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-117880229 * a / 59762880 - 583087 * p / 332016 + 811187 * w / 2490120 +
      647334073 / 2231147520) +
      (1409009 / 3320160) * max 0 (10 * a / 3 + 2 * w - 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-223905977 * a / 516834 - 111823780 * p / 258417 + 14021042 * w / 86139 +
      224422811 / 6431712)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-34968964075 * a / 69331761 - 111823780 * p / 258417 + 134019015116 * w /
      1178639937 + 694303317875 / 15530314464)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-9379204661 * a / 18577311 - 111823780 * p / 258417 + 18953285012 * w / 167195799
      + 1676931804901 / 37451858976)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-14414008729 * a / 29459538 - 111823780 * p / 258417 + 634062590 * w / 4909923 +
      139569149035 / 3299468256) +
      (660547216 / 4909923) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc1 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-14414008729 * a / 29459538 - 111823780 * p / 258417 + 634062590 * w / 4909923 +
      139569149035 / 3299468256) +
      (660547216 / 4909923) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (390025 * a / 102 - 470895 * p / 17 + w / 8 + 9 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_14 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5796939 * a / 4832 - 1157455 * p / 2416 + w / 8 + 63814649 / 541184)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_15 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-8400489 * a / 17678 - 4195825 * p / 8839 + 12622831 * w / 70712 + 75763503 /
      1979936)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_16 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5796939 * a / 4832 - 1157455 * p / 2416 + w / 8 + 63814649 / 541184)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_17 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5796939 * a / 4832 - 1157455 * p / 2416 + w / 8 + 63814649 / 541184)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_18 (rows : O2LeftRows P a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 4 a p w)
    (_hc0 : (-a / 2 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-147094553 * a / 137374 - 33568625 * p / 68687 + 168255247 * w / 549496 +
      3971057365 / 46157664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell04.left_four_leaf_18
  exact hbound.trans_lt hcost

end FinalLeftFour4

open FinalLeftFour4

theorem o2_left_four_cell_4 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 1877 / 20000 ≤ a) (hhi : a ≤ 47 / 500)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a / 2 - w + 47 / 420)
  · by_cases hcut1 : 0 ≤ (a + 20 * w / 29 - 4 / 29)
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
