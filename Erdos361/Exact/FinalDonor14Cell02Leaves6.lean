module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell02.Leaves6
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
theorem middle_leaf_36 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (267633902 * a / 280435857 - 37061660 * p / 93478619 - 4859792 * w / 93478619 +
    1995986 / 93478619)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_36
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_37 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (93 * a / 160 - 8 * p / 15 + 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_37
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_38 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (120909 * a / 192050 - 8 * p / 5 - 6492 * w / 96025 + 1351129 / 21509600)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_38
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_39 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (212364813 * a / 234301000 - 8 * p / 5 - 13463 * w / 1171505 + 78111329 /
    2460160500)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_39
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_40 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (8990543 * a / 22143 - 1746529 * p / 671 + 448000 * w / 7381 - 2800 / 183)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3, _hc4, _hc5])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_40
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_41 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-207777 * a / 95 - 32237 * p / 19 - 69888 * w / 95 + 125029 / 475) +
      (69888 / 475) * max 0 (5 * a + 5 * w - 121 / 168)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_41
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_42 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : 0 ≤ (2 * a / 3 + w - 47 / 420))
    (_hc4 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc5 : (a - 27 / 280) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-99193 * a / 95 - 32237 * p / 19 - 69888 * w / 95 + 72676 / 475) +
      (69888 / 475) * max 0 (5 * a + 5 * w - 121 / 168)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_42
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell02

end Erdos361.Reciprocal
