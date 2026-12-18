module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell01.Leaves4
import Erdos361.Exact.FinalDonor14Bound
public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict O2 word certificates for the parameter-four donor -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

namespace O2MiddleCertificatesCell01

set_option maxHeartbeats 2000000 in
theorem middle_leaf_32 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_32
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_33 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-473 * a / 610 - 8 * p / 5 + 221 * w / 1220 + 2701 / 14640)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_33
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_34 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-22810777 * a / 14112 - 92250 * p / 7 + 20521 * w / 392 + 694123 / 2352) +
      (500) * max 0 (3 * a + 3 * w - 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_34
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_35 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-54477501 * a / 378400 - 166724 * p / 99 + 6453527 * w / 35475 + 132111053 /
    5959800) +
      (82768 / 495) * max 0 (-2 * a - 3 * w / 8 + 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_35
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_36 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-717448 * a / 927 - 500397 * p / 103 + 315125 / 2472) +
      (217000 / 309) * max 0 (35 * a / 32 - 47 / 448)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_36
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_37 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4049 * a / 3282 - 225 * p / 547 - 4 * w / 547 - 109 / 15316) +
      (34 / 2735) * max 0 (-9 * a - 3 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_37
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_38 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_38
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_39 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-903 * a / 488 - 8 * p / 5 - 511 * w / 1220 + 32449 / 102480)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_39
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_40 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-15754777 * a / 14112 - 92250 * p / 7 - 371479 * w / 392 + 694123 / 2352) +
      (14943 / 14) * max 0 (3 * a / 8 - 3 * w / 4) +
      (500) * max 0 (-a + 2 * w) +
      (14943 / 14) * max 0 (-27 * a / 8 - 9 * w / 8 + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_40
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_41 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : (-13 * a / 24 + w) ≤ 0)
    (_hc6 : (a + 24 * w / 43 - 37 / 301) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-380197 * a / 103200 - 166724 * p / 99 - 3499619 * w / 35475 + 132111053 /
    5959800) +
      (165536 / 495) * max 0 (3 * a / 8 - 3 * w / 4) +
      (39812584 / 106425) * max 0 (-3 * a / 8 + 3 * w / 4) +
      (82768 / 495) * max 0 (-2 * a - 3 * w / 8 + 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_41
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell01

end Erdos361.Reciprocal
