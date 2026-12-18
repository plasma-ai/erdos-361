module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell04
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
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (85741 * a / 859324 - 288085 * p / 214831 - 58142 * w / 214831 + 153661 / 1288986)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_1
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-557737 * a / 206250 - 8 * p / 5 - 31412 * w / 103125 + 34743 / 87500)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_2
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_3
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_4
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (24571 * a / 13974 - 17060 * p / 2329)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_5
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
private theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (11 * a / 6 - 8 * p)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_6
  exact hbound.trans_lt hcost

theorem o2_middle_cell_4 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  rcases hsplit (2 * a) with hLthree0 | hDthree0
  · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
    · rcases hsplit (6 / 25) with hLthree2 | hDthree2
      · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
        · rcases hsplit (3 * a) with hLthree4 | hDthree4
          · exact middle_leaf_6 rows hlo hhi gates hLthree4
          · exact middle_leaf_5 rows hlo hhi gates hLthree3 hDthree4
        · exact middle_leaf_4 rows hlo hhi gates hLthree2 hDthree3
      · exact middle_leaf_3 rows hlo hhi gates hLthree1 hDthree2
    · exact middle_leaf_2 rows hlo hhi gates hLthree0 hDthree1
  · exact middle_leaf_1 rows hlo hhi gates hDthree0

end Erdos361.Reciprocal
