module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell03.Leaves1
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

namespace O2MiddleCertificatesCell03

theorem middle_leaf_1 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_2 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_3 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_4 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_5 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_6 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

set_option maxHeartbeats 2000000 in
theorem middle_leaf_7 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4779965 * a / 4980168 - 41435 * p / 276676 - 31969 * w / 830028 + 168979 /
    9960336)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_7
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_8 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-2566 * a / 2277 - 186 * p / 253 + 1184 / 5313)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_8
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_9 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-63464639 * a / 27183258 - 204695 * p / 27129 - 1000821 * w / 6040724 +
    2521164883 / 6089049792)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_9
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_10 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-1401 * a / 2672 - 5 * p - 57 * w / 668 + 7717 / 37408)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_10
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_11 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-1339 * a / 256 - 625 * p / 64 + 29 * w / 128 + 235 / 336)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_11
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_12 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-a / 20 - 8 * p + 8 * w / 5 + 13 / 120)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_12
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_13 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4779965 * a / 4980168 - 41435 * p / 276676 - 31969 * w / 830028 + 168979 /
    9960336)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_13
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_14 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_14
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_15 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (112385 * a / 496 - 1110365 * p / 496 - 37 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_15
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell03

end Erdos361.Reciprocal
