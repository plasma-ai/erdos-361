module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell05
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
    (hlo : 391 / 4000 ≤ a) (hhi : a ≤ 49 / 500) (gates : O2MiddleGates a p w)
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (11 * a / 6 - 8 * p) +
      (1) * max 0 (-9 * a / 2 + 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.middle_leaf_1
  exact hbound.trans_lt hcost

theorem o2_middle_cell_5 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 391 / 4000 ≤ a) (hhi : a ≤ 49 / 500)
    (_hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) < 3 / 28 := by
  exact middle_leaf_1 rows hlo hhi gates

end Erdos361.Reciprocal
