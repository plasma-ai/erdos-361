module

import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves1
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves2
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves3
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves4
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves5
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves6
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves7
import all Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01.Leaves8
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.Exact.FinalDonor14Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict left bounds for parameter five, cell 1 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace FinalLeftFive1

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (899 * a / 1568 + 5 * w / 49 + 1499 / 32928)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_6
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-259 * a / 64 - 7 * p / 8 - 5 * w / 32 + 673 / 1344)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (122881 / 1149120)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (13361 / 124768)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : 0 ≤ (a + 12 * w / 17 - 12 / 85))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-215 * a / 192 - p / 2 - w / 16 + 61 / 280)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_13 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_14 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_15 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2473 * a / 4704 + 625 / 10976)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_16 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_17 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2018412139 * a / 8483909184 + 983452 * w / 14729009 + 796008373 / 9897894048) +
      (28451795 / 265122162) * max 0 (103 * a / 32 + 9 * w / 8 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_18 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-119 * a / 240 + w / 16 + 28471 / 191520) +
      (1 / 2) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_18
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_19 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : 0 ≤ (a + 30 * w / 43 - 6 / 43))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-1648583 * a / 3719760 - p / 2 - 7113 * w / 247984 + 1143107 / 7439520) +
      (1 / 2) * max 0 (-7 * a / 6 - w / 4 + 1 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_19
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_20 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_20
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_21 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_21
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_22 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_22
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_23 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_23
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_24 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2473 * a / 4704 + 625 / 10976)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_24
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_25 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_25
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_26 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (250931059 * a / 8483909184 - 6861393 * w / 117832072 + 305284297 / 2827969728) +
      (1 / 2) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_26
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_27 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-30007 * a / 80480 - 7 * p / 8 - 2069 * w / 32192 + 2083183 / 13520640)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_27
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_28 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-2472024949 * a / 361896 - 125983147 * p / 16853 - 5377817979 * w / 2292008 +
      169083794147 / 192528672) +
      (188002612 / 286501) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (126000000 / 16853) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_28
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_29 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_29
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_30 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_30
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_31 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_31
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_32 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_32
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_33 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (899 * a / 1568 + 5 * w / 49 + 1499 / 32928)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_33
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_34 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_34
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_35 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (7 * a / 12 + 3 * w / 16 + 9 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_35
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_36 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (329 * a / 384 + 5 * w / 32 + 13 / 768)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_36
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_37 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-19 * a / 8 - p / 2 - 3 * w / 8 + 239 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_37
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_38 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_38
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_39 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_39
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_40 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_40
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_41 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_41
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_42 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (2473 * a / 4704 + 625 / 10976)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_42
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_43 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_43
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_44 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-636962401 * a / 1060488648 - 28451795 * w / 235664144 + 482032405 / 2827969728)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_44
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_45 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : (a + 12 * w / 121 - 12 / 121) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-16799177 * a / 1646 - 8399177 * p / 823 + 25200823 * w / 6584 + 151207407 /
      184352)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_45
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_46 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_46
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_47 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_47
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_48 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_48
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_49 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_49
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_50 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (899 * a / 1568 + 5 * w / 49 + 1499 / 32928)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_50
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_51 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_51
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_52 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-143 * a / 32 + 25 / 48)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_52
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_53 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : (3 * a / 4 - w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-4 * a - 5 * w / 8 + 25 / 48)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_53
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_54 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_54
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_55 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-38807 * a / 43312 + 889 * w / 346496 + 5511043 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_55
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_56 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (95477219 * a / 231719200 + 889 * w / 346496 + 5298248233 / 77857651200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_56
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_57 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (58753 * a / 1251900 + 224108 / 2190825)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_57
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_58 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (104 * a / 147 + 55 / 1372)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_58
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_59 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_59
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_60 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (7 * a / 12 + 3 * w / 16 + 9 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_60
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_61 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7 * a / 16 - 7 * p / 8 - 7 * w / 64 + 8329 / 51072)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_61
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_62 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 55 - 47 / 385))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-a / 3 - 2 * p / 3 - w / 12 + 261617 / 1723680)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_62
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_63 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_63
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_64 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-38807 * a / 43312 + 889 * w / 346496 + 5511043 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_64
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_65 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (95477219 * a / 231719200 + 889 * w / 346496 + 5298248233 / 77857651200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_65
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_66 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (58753 * a / 1251900 + 224108 / 2190825)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_66
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_67 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (104 * a / 147 + 55 / 1372)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_67
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_68 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_68
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_69 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (7 * a / 12 + 3 * w / 16 + 9 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_69
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_70 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-589 * a / 1280 - 7 * p / 8 - 5 * w / 32 + 85973 / 510720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_70
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_71 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : 0 ≤ (29 * a / 60 + w - 47 / 420))
    (_hc4 : (a + 24 * w / 55 - 47 / 385) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-590461 * a / 118 - 574501 * p / 59 + 1723739 * w / 472 + 4443795 / 13216)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_71
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_72 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_72
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_73 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-38807 * a / 43312 + 889 * w / 346496 + 5511043 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_73
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_74 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (95477219 * a / 231719200 + 889 * w / 346496 + 5298248233 / 77857651200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_74
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_75 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (58753 * a / 1251900 + 224108 / 2190825)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_75
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_76 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (104 * a / 147 + 55 / 1372)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_76
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_77 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_77
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_78 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-7 * a / 176 - 7 * p / 88 - 7 * w / 704 + 3323 / 29568)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_78
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_79 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-3831 * a / 7744 - 3831 * p / 3872 - 3831 * w / 30976 + 74083 / 433664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_79
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_80 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : 0 ≤ (a + 36 * w / 47 - 1 / 7))
    (_hc3 : (29 * a / 60 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-735693907 * a / 251236 - 574453 * p / 107 - 827275871 * w / 502472 + 6257858169
      / 14069216) +
      (574560 / 107) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_80
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_81 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_82 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_83 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_84 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_85 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_86 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    (_hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_87 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_88 (_rows : O2LeftRows P a p w)
    (_hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (_hc2 : (a + 36 * w / 47 - 1 / 7) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  exfalso; linarith only [_hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity,
      hmass, _hc0, _hc1, _hc2]

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_89 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_89
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_90 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-38807 * a / 43312 + 889 * w / 346496 + 5511043 / 29105664)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_90
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_91 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (95477219 * a / 231719200 + 889 * w / 346496 + 5298248233 / 77857651200)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_91
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_92 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (58753 * a / 1251900 + 224108 / 2190825)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_92
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_93 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (37 * a / 49 + 5 * w / 49 + 59 / 2058) +
      (8 / 49) * max 0 (-7 * a / 24 - 5 * w / 8 + 47 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_93
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_94 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_94
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_95 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-37 * a / 78 + 55 / 364)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_95
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_96 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-193223 * a / 444800 - 7007 * p / 13900 - 7007 * w / 111200 + 29447 / 186816) +
      (1423 / 13900) * max 0 (-23 * a / 16 - 9 * w / 8 + 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_96
  exact hbound.trans_lt hcost

set_option maxHeartbeats 3000000 in
private theorem left_five_leaf_97 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : (-a + 37 / 399) ≤ 0)
    (_hc1 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  let cost : ℝ := (-701755 * a / 306 - 114895 * p / 17 - 701755 * w / 1224 + 34145575 / 102816)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR,
        hdensity, hmass, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2LeftFiveCertificatesCell01.left_five_leaf_97
  exact hbound.trans_lt hcost

end FinalLeftFive1

open FinalLeftFive1

theorem o2_left_five_cell_1 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    (hsplit4 : ∀ L : ℝ, T7.SlopeUpTo P (5 / 18) L ∨ T7.DenseBelow P (5 / 18) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a + 37 / 399)
  · by_cases hcut1 : 0 ≤ (3 * a / 4 - w)
    · by_cases hcut2 : 0 ≤ (a + 12 * w / 17 - 12 / 85)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                  · exact left_five_leaf_10 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree5
                  · exact left_five_leaf_9 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree4 hDthree5
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_8 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4
                      hLfour0
                  · exact left_five_leaf_7 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree3 hDthree4
                      hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_6 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3
                    hLfour0
                · exact left_five_leaf_5 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree2 hDthree3
                    hDfour0
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_4 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2
                  hLfour0
              · exact left_five_leaf_3 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree1 hDthree2
                  hDfour0
          · exact left_five_leaf_2 rows hlo hhi gates hcut0 hcut1 hcut2 hLthree0 hDthree1
        · exact left_five_leaf_1 rows hlo hhi gates hcut0 hcut1 hcut2 hDthree0
      · by_cases hcut3 : 0 ≤ (a + 12 * w / 121 - 12 / 121)
        · by_cases hcut4 : 0 ≤ (-7 * a / 15 - w + 47 / 420)
          · by_cases hcut5 : 0 ≤ (a + 30 * w / 43 - 6 / 43)
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                        · exact left_five_leaf_19 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree5
                        · exact left_five_leaf_18 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree4 hDthree5
                      · exact left_five_leaf_17 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree3 hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_16 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree2 hDthree3 hLfour0
                      · exact left_five_leaf_15 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 hcut5 hLthree2 hDthree3 hDfour0
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_14 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 hcut5 hLthree1 hDthree2 hLfour0
                    · exact left_five_leaf_13 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 hcut5 hLthree1 hDthree2 hDfour0
                · exact left_five_leaf_12 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hcut4 hcut5 hLthree0 hDthree1
              · exact left_five_leaf_11 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hcut3 hcut4 hcut5 hDthree0
            · rcases hsplit (2 * a) with hLthree0 | hDthree0
              · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
                · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                  · rcases hsplit (3 * a) with hLthree3 | hDthree3
                    · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                      · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                        · exact left_five_leaf_28 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5))
                            hLthree4 hLfour0
                        · exact left_five_leaf_27 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                            (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5))
                            hLthree4 hDfour0
                      · exact left_five_leaf_26 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree3
                          hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_25 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2
                          hDthree3 hLfour0
                      · exact left_five_leaf_24 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree2
                          hDthree3 hDfour0
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_23 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                        hLfour0
                    · exact left_five_leaf_22 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree1 hDthree2
                        hDfour0
                · exact left_five_leaf_21 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hLthree0 hDthree1
              · exact left_five_leaf_20 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hcut3 hcut4 (le_of_lt (lt_of_not_ge hcut5)) hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                      · exact left_five_leaf_37 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree5
                      · exact left_five_leaf_36 rows hlo hhi gates hcut0 hcut1 (le_of_lt
                          (lt_of_not_ge hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4
                          hDthree5
                    · exact left_five_leaf_35 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_34 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_33 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                        hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_32 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_31 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_30 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                  hcut2)) hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_five_leaf_29 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                hcut3 (le_of_lt (lt_of_not_ge hcut4)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · exact left_five_leaf_45 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree4
                  · exact left_five_leaf_44 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_43 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hLfour0
                  · exact left_five_leaf_42 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                      hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_41 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hLfour0
                · exact left_five_leaf_40 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge
                    hcut2)) (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hDfour0
            · exact left_five_leaf_39 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
                (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_38 rows hlo hhi gates hcut0 hcut1 (le_of_lt (lt_of_not_ge hcut2))
              (le_of_lt (lt_of_not_ge hcut3)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · exact left_five_leaf_53 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree4
              · exact left_five_leaf_52 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree3 hDthree4
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_51 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree2 hDthree3 hLfour0
              · exact left_five_leaf_50 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                  hLthree2 hDthree3 hDfour0
          · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
            · exact left_five_leaf_49 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree1 hDthree2 hLfour0
            · exact left_five_leaf_48 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1))
                hLthree1 hDthree2 hDfour0
        · exact left_five_leaf_47 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hLthree0
            hDthree1
      · exact left_five_leaf_46 rows hlo hhi gates hcut0 (le_of_lt (lt_of_not_ge hcut1)) hDthree0
  · by_cases hcut1 : 0 ≤ (-a - 36 * w / 103 + 12 / 103)
    · by_cases hcut2 : 0 ≤ (a + 36 * w / 47 - 1 / 7)
      · by_cases hcut3 : 0 ≤ (29 * a / 60 + w - 47 / 420)
        · by_cases hcut4 : 0 ≤ (a + 24 * w / 55 - 47 / 385)
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_62 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 hcut2 hcut3 hcut4 hLthree4 hLfour0
                      · exact left_five_leaf_61 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 hcut2 hcut3 hcut4 hLthree4 hDfour0
                    · exact left_five_leaf_60 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 hcut4 hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_59 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 hcut4 hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_58 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 hcut4 hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_57 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hcut3 hcut4 hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_56 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hcut3 hcut4 hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_55 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hcut2 hcut3 hcut4 hLthree0 hDthree1
            · exact left_five_leaf_54 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
                hcut3 hcut4 hDthree0
          · rcases hsplit (2 * a) with hLthree0 | hDthree0
            · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
              · rcases hsplit (6 / 25) with hLthree2 | hDthree2
                · rcases hsplit (3 * a) with hLthree3 | hDthree3
                  · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                    · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                      · exact left_five_leaf_71 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hLfour0
                      · exact left_five_leaf_70 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                          hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree4 hDfour0
                    · exact left_five_leaf_69 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree3 hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_68 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hLfour0
                    · exact left_five_leaf_67 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree2 hDthree3 hDfour0
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_66 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hLfour0
                  · exact left_five_leaf_65 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree1 hDthree2 hDfour0
              · exact left_five_leaf_64 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hcut2 hcut3 (le_of_lt (lt_of_not_ge hcut4)) hLthree0 hDthree1
            · exact left_five_leaf_63 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
                hcut3 (le_of_lt (lt_of_not_ge hcut4)) hDthree0
        · rcases hsplit (2 * a) with hLthree0 | hDthree0
          · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
            · rcases hsplit (6 / 25) with hLthree2 | hDthree2
              · rcases hsplit (3 * a) with hLthree3 | hDthree3
                · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                  · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                    · exact left_five_leaf_80 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree4 hLfour0
                    · exact left_five_leaf_79 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                        hcut1 hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree4 hDfour0
                  · exact left_five_leaf_78 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree3 hDthree4
                · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                  · exact left_five_leaf_77 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hLfour0
                  · exact left_five_leaf_76 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                      hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree2 hDthree3 hDfour0
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_75 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hLfour0
                · exact left_five_leaf_74 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    hcut2 (le_of_lt (lt_of_not_ge hcut3)) hLthree1 hDthree2 hDfour0
            · exact left_five_leaf_73 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
                (le_of_lt (lt_of_not_ge hcut3)) hLthree0 hDthree1
          · exact left_five_leaf_72 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hcut2
              (le_of_lt (lt_of_not_ge hcut3)) hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (3 * a) with hLthree3 | hDthree3
              · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
                · exact left_five_leaf_88 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hLthree4
                · exact left_five_leaf_87 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hLthree3 hDthree4
              · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
                · exact left_five_leaf_86 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3 hLfour0
                · exact left_five_leaf_85 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                    (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3 hDfour0
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_84 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2 hLfour0
              · exact left_five_leaf_83 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2 hDfour0
          · exact left_five_leaf_82 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
              (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact left_five_leaf_81 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 (le_of_lt
            (lt_of_not_ge hcut2)) hDthree0
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (3 * a) with hLthree3 | hDthree3
            · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
              · rcases hsplit4 (2 * a) with hLfour0 | hDfour0
                · exact left_five_leaf_97 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) hLthree4 hLfour0
                · exact left_five_leaf_96 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                    (le_of_lt (lt_of_not_ge hcut1)) hLthree4 hDfour0
              · exact left_five_leaf_95 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hLthree3 hDthree4
            · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
              · exact left_five_leaf_94 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hLthree2 hDthree3 hLfour0
              · exact left_five_leaf_93 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hLthree2 hDthree3 hDfour0
          · rcases hsplit4 (3 / 20) with hLfour0 | hDfour0
            · exact left_five_leaf_92 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hLthree1 hDthree2 hLfour0
            · exact left_five_leaf_91 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hLthree1 hDthree2 hDfour0
        · exact left_five_leaf_90 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
            (lt_of_not_ge hcut1)) hLthree0 hDthree1
      · exact left_five_leaf_89 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
          (lt_of_not_ge hcut1)) hDthree0

end Erdos361.Reciprocal
