module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell01.Leaves6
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
theorem middle_leaf_53 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (7 * a / 8 - 2 * p + 3 * w / 4)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_53
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_54 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : (-41 * a / 48 - w + 47 / 336) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-337 * a / 108 - 457 * p / 108 + 2 * w / 9 + 37 / 84)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell01.middle_leaf_54
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell01

end Erdos361.Reciprocal
