module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell02.Leaves14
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

namespace O2MiddleCertificatesCell02

set_option maxHeartbeats 2000000 in
theorem middle_leaf_106 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (234222832 * a / 280435857 - 37061660 * p / 93478619 - 4859792 * w / 93478619 +
    9198892 / 280435857)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_106
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_107 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (93 * a / 160 - 8 * p / 15 + 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_107
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_108 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (120909 * a / 192050 - 8 * p / 5 - 6492 * w / 96025 + 1351129 / 21509600)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_108
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_109 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (147298273 * a / 234301000 - 8 * p / 5 - 13463 * w / 1171505 + 143769383 /
    2460160500)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_109
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_110 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-280409 * a / 34320 - 5 * p - 22301 * w / 20020 + 796511 / 800800) +
      (1) * max 0 (49 * a / 16 + 3 * w / 4 - 37 / 112)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_110
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_111 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-5 * a - 5 * p + 2251 / 3520)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_111
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_112 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : (a + 20 * w / 31 - 4 / 31) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-1979 * a - 158329 * p / 71 + 106315 / 497)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5, _hc6, _hc7])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_112
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell02

end Erdos361.Reciprocal
