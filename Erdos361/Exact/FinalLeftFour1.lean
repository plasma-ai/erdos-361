module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell01.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFourCertificates.Cell01.Leaves2
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter four, cell 1 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFour1

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (155343125 * a / 8216 - 50417245 * p / 1027 + 10083449 * w / 1027 - 809437795 /
      460096)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-638559 * a / 578 - 319135 * p / 289 + 958561 * w / 2312 + 5752233 / 64736)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (144739 * a / 1734 - 319135 * p / 289 + 241391 * w / 867 - 301171 / 24276)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-319135 * p / 289 + 63827 * w / 289 - 25 / 28)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2598081 * a / 9248 - 319135 * p / 289 + 958561 * w / 2312 - 641573 / 16184)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-5556417 * a / 4624 - 319135 * p / 289 + 63827 * w / 289 + 3577897 / 32368)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-333993145 * a / 171086828 - 485966590 * p / 42771707 - w + 925 / 1848) +
      (76775772 / 42771707) * max 0 (-17 * a / 12 + 2 * w)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-889371 * a / 208 - 63955 * p / 13 + 12791 * w / 13 + 576011 / 1456)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-63955 * p / 13 + 12791 * w / 13 - 25 / 28)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-63955 * p / 13 + 12791 * w / 13 - 25 / 28)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2144927 * a / 1248 - 63955 * p / 13 - 62831 * w / 312 + 515791 / 2184) +
      (63968 / 13) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (a - 37 / 399))
    (_hc1 : (-a - 20 * w / 29 + 4 / 29) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-63955 * p / 13 + 12791 * w / 13 - 25 / 28)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (48896 * a / 204299 - 103101275 * p / 12053641 + 70221705 * w / 48214564 +
      203796725 / 2025011688) +
      (2) * max 0 (-3 * a / 2 + 2 * w)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_14 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-978761679523 * a / 27806304 - 1315100 * p / 107 + 22600229119 * w / 18537536 +
      5202149854789 / 1557153024) +
      (1315207 / 107) * max 0 (121 * a / 96 + w / 8 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_15 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-551606325437 * a / 25477770 - 1315100 * p / 107 + 6279611424 * w / 4246295 +
      5902720503247 / 2853510240) +
      (13293665536 / 12738885) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_16 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-40552858843 * a / 2983588 - 1315100 * p / 107 + 10889246767 * w / 5967176 +
      108560818111 / 83540464) +
      (3322837086 / 745897) * max 0 (2 * a / 3 + w / 8 - 47 / 672) +
      (3322837086 / 745897) * max 0 (-3 * a / 8 + w / 2)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_17 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-142557936597 * a / 8962106 - 1315100 * p / 107 + 10685143712 * w / 4481053 +
      1483337925463 / 1003755872) +
      (39880996608 / 4481053) * max 0 (13 * a / 32 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_four_leaf_18 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 4 a p w)
    (_hc0 : (a - 37 / 399) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-428021875 * a / 860406 - 448582100 * p / 143401 + 89716420 * w / 143401 +
      4355936177 / 96365472)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFourCertificatesCell01.left_four_leaf_18
  exact hbound.trans_lt hcost

end FinalLeftFour1

open FinalLeftFour1

theorem o2_left_four_cell_1 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (a - 37 / 399)
  · by_cases hcut1 : 0 ≤ (-a - 20 * w / 29 + 4 / 29)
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
