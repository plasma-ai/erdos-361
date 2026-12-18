module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell01.Leaves2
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
theorem middle_leaf_13 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4049 * a / 3282 - 225 * p / 547 - 4 * w / 547 - 109 / 15316) +
      (95 / 547) * max 0 (-7 * a / 6 + 2 * w)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_14 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_15 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-473 * a / 610 - 8 * p / 5 + 221 * w / 1220 + 2701 / 14640)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_15
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_16 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (8435 * a / 78336 - 2 * p + 181 * w / 1020 + 1284739 / 12240000) +
      (7 / 100) * max 0 (-15 * a / 2 - 5 * w + 1) +
      (7 / 100) * max 0 (45 * a / 16 + 15 * w / 8 - 3 / 8) +
      (584 / 2295) * max 0 (21 * a / 8 + 9 * w / 4 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_17 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (25 * a / 32 - 5 * p + 3 * w / 2) +
      (1) * max 0 (7 * a / 32 - 3 * w / 8) +
      (7 / 78) * max 0 (-83 * a / 32 - 9 * w / 4 + 3 / 8) +
      (146 / 663) * max 0 (-7 * a - 6 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_18 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : 0 ≤ (a + 4 * w / 7 - 37 / 294))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (17 * a / 24 - 8 * p + 9 * w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_18
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_19 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : 0 ≤ (-13 * a / 24 + w))
    (_hc6 : 0 ≤ (a + 18 * w / 53 - 6 / 53))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4049 * a / 3282 - 225 * p / 547 - 4 * w / 547 - 109 / 15316)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_19
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_20 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : 0 ≤ (-13 * a / 24 + w))
    (_hc6 : 0 ≤ (a + 18 * w / 53 - 6 / 53))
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
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_20
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_21 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : 0 ≤ (-13 * a / 24 + w))
    (_hc6 : 0 ≤ (a + 18 * w / 53 - 6 / 53))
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
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_21
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_22 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc4 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc5 : 0 ≤ (-13 * a / 24 + w))
    (_hc6 : 0 ≤ (a + 18 * w / 53 - 6 / 53))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-35323333 * a / 14112 - 92250 * p / 7 + 2335729 * w / 392 + 176123 / 2352) +
      (175087 / 882) * max 0 (43 * a / 16 + 9 * w / 4 - 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_22
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell01

end Erdos361.Reciprocal
