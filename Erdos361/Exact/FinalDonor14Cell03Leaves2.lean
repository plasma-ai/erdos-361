module

import all Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell03.Leaves2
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

set_option maxHeartbeats 2000000 in
theorem middle_leaf_16 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_16
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_17 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_17
  exact hbound.trans_lt hcost

set_option maxHeartbeats 2000000 in
theorem middle_leaf_18 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) < 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (616165 * a / 1592 - 6006835 * p / 1592 - 37 / 224)
  have hcost : cost < 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have hbound : P (37 / 84) ≤ cost := by
    retain_bound Erdos361.Row6.O2MiddleCertificatesCell03.middle_leaf_18
  exact hbound.trans_lt hcost

end O2MiddleCertificatesCell03

end Erdos361.Reciprocal
