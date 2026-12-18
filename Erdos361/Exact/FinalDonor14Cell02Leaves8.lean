module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell02.Leaves8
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
theorem middle_leaf_50 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (267633902 * a / 280435857 - 37061660 * p / 93478619 - 4859792 * w / 93478619 +
    1995986 / 93478619)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_50
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_51 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (93 * a / 160 - 8 * p / 15 + 37 / 672)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_51
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_52 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (120909 * a / 192050 - 8 * p / 5 - 6492 * w / 96025 + 1351129 / 21509600)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1,
        _hc2, _hc3])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_52
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_53 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (161494609 * a / 234301000 - 8 * p / 5 - 3885659 * w / 29287625 + 143769383 /
    2460160500) +
      (1232 / 7625) * max 0 (43 * a / 32 + 3 * w / 4 - 37 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_53
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_54 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (8990543 * a / 22143 - 1746529 * p / 671 + 448000 * w / 7381 - 2800 / 183) +
      (89600 / 671) * max 0 (-9 * a - 3 * w + 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_54
  exact hbound.trans_lt hcost

set_option maxHeartbeats 4000000 in
theorem middle_leaf_55 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-67712315554 * a / 29936805 - 12373285503 * p / 9978935 - 3051097929 * w /
    7983148 + 1380387918659 / 5588203600) +
      (3875890261 / 199578700) * max 0 (-5 * a / 3 + 9 / 56) +
      (1) * max 0 (5 * a / 3 - 9 / 56) +
      (1) * max 0 (-9 * a / 8 - 9 * w / 4 + 47 / 224) +
      (1) * max 0 (23 * a / 6 + 4 * w - 47 / 84) +
      (1) * max 0 (-17 * a / 12 + 3 * w) +
      (4094491696 / 9978935) * max 0 (11 * a / 8 + 3 * w / 4 - 37 / 224) +
      (3875890261 / 199578700) * max 0 (5 * a + 5 * w - 121 / 168) +
      (4094491696 / 9978935) * max 0 (2 * a + 3 * w / 8 - 47 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_55
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_56 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (a - 37 / 385))
    (_hc1 : 0 ≤ (-a - 20 * w / 31 + 4 / 31))
    (_hc2 : (-a / 2 + w) ≤ 0)
    (_hc3 : (2 * a / 3 + w - 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-4695770455 * a / 2522472 - 440273029 * p / 210206 + 24490718 * w / 105103 +
    3351382345 / 17657304) +
      (4803661 / 210206) * max 0 (-91 * a / 32 - 9 * w / 4 + 3 / 8) +
      (1) * max 0 (4 * a + 4 * w - 47 / 84) +
      (1) * max 0 (-9 * a / 8 - 9 * w / 4 + 47 / 224) +
      (1) * max 0 (-11 * a / 2 - 4 * w + 121 / 168) +
      (4803661 / 210206) * max 0 (-17 * a / 12 + 3 * w) +
      (57851936 / 105103) * max 0 (-119 * a / 32 - 3 * w / 8 + 3 / 8) +
      (4803661 / 210206) * max 0 (-107 * a / 32 + 15 * p / 2 - 3 * w + 3 / 8)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell02.middle_leaf_56
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell02

end Erdos361.Reciprocal
