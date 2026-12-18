module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell07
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

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_1 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-5 * a / 132 - 7 * p / 11 - 2 * w / 11 + 37 / 308) +
      (1 / 11) * max 0 (113 * a / 12 + 2 * w - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-193 * a / 1056 - 8 * p / 11 - 2 * w / 11 + 333 / 2464) +
      (1 / 11) * max 0 (113 * a / 12 + 2 * w - 1)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 4 - 65 * p / 16 - 45 * w / 256 + 15 / 224) +
      (9 / 16) * max 0 (-17 * a / 6 + 47 / 168) +
      (1413229 / 12842240) * max 0 (-9 * a - 3 * w + 1) +
      (9 / 16) * max 0 (-a + 5 * w / 2)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-179 * a / 456 - 30 * p / 19 - 15 * w / 38 + 545 / 3192) +
      (4 / 19) * max 0 (23 * a / 16 + 15 * w / 8 - 47 / 224) +
      (31759 / 5718810) * max 0 (-17 * a / 6 + 47 / 168) +
      (31759 / 5718810) * max 0 (-9 * a - 3 * w + 1) +
      (4 / 19) * max 0 (17 * a / 6 - 47 / 168) +
      (5 / 19) * max 0 (3 * w - 5 / 42)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-61 * a / 96 - 7 * p / 3 - w / 4 + 131 / 672) +
      (1 / 3) * max 0 (113 * a / 32 + 3 * w / 4 - 3 / 8) +
      (67723 / 451485) * max 0 (-9 * a - 3 * w + 1) +
      (1 / 3) * max 0 (3 * w - 5 / 42)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-76 * a / 311 - 76 * p / 311 + 663 / 4976)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_6
  exact hbound.trans_lt hcost

private theorem middle_leaf_7 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_8 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_9 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_10 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_11 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_12 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_13 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_14 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_15 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_16 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_17 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_18 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_19 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_20 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_21 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_22 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_23 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_24 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_25 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a + w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

theorem o2_middle_cell_7 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  by_cases hcut0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371)
  · rcases hsplit (2 * a) with hLthree0 | hDthree0
    · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
      · rcases hsplit (6 / 25) with hLthree2 | hDthree2
        · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
          · rcases hsplit (3 * a) with hLthree4 | hDthree4
            · exact middle_leaf_6 rows hlo hhi gates hcut0 hLthree4
            · exact middle_leaf_5 rows hlo hhi gates hcut0 hLthree3 hDthree4
          · exact middle_leaf_4 rows hlo hhi gates hcut0 hLthree2 hDthree3
        · exact middle_leaf_3 rows hlo hhi gates hcut0 hLthree1 hDthree2
      · exact middle_leaf_2 rows hlo hhi gates hcut0 hLthree0 hDthree1
    · exact middle_leaf_1 rows hlo hhi gates hcut0 hDthree0
  · by_cases hcut1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8)
    · rcases hsplit (2 * a) with hLthree0 | hDthree0
      · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
        · rcases hsplit (6 / 25) with hLthree2 | hDthree2
          · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
            · rcases hsplit (3 * a) with hLthree4 | hDthree4
              · exact middle_leaf_12 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree4
              · exact middle_leaf_11 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1
                  hLthree3 hDthree4
            · exact middle_leaf_10 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree2
                hDthree3
          · exact middle_leaf_9 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree1
              hDthree2
        · exact middle_leaf_8 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree0
            hDthree1
      · exact middle_leaf_7 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hDthree0
    · by_cases hcut2 : 0 ≤ (a - 9 / 91)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
              · rcases hsplit (3 * a) with hLthree4 | hDthree4
                · exact middle_leaf_18 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                    (lt_of_not_ge hcut1)) hcut2 hLthree4
                · exact middle_leaf_17 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                    (lt_of_not_ge hcut1)) hcut2 hLthree3 hDthree4
              · exact middle_leaf_16 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) hcut2 hLthree2 hDthree3
            · exact middle_leaf_15 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) hcut2 hLthree1 hDthree2
          · exact middle_leaf_14 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
              (lt_of_not_ge hcut1)) hcut2 hLthree0 hDthree1
        · exact middle_leaf_13 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
            (lt_of_not_ge hcut1)) hcut2 hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
              · rcases hsplit (3 * a) with hLthree4 | hDthree4
                · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                  · exact middle_leaf_25 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree5
                  · exact middle_leaf_24 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0))
                      (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree4
                      hDthree5
                · exact middle_leaf_23 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                    (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree3 hDthree4
              · exact middle_leaf_22 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                  (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3
            · exact middle_leaf_21 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
                (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2
          · exact middle_leaf_20 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
              (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact middle_leaf_19 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt
            (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hDthree0

end Erdos361.Reciprocal
