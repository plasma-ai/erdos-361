module

public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # O2 word certificates -/

@[expose] public section

namespace Erdos361.Row6

open Shared

variable {P : ℝ → ℝ} {a p w : ℝ}


set_option maxHeartbeats 1000000 in
private theorem middle_leaf_1 (rows : O2MiddleRows P a p w)
    (hlo : 391 / 4000 ≤ a) (hhi : a ≤ 49 / 500) (gates : O2MiddleGates a p w)
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (11 * a / 6 - 8 * p) +
      (1) * max 0 (-9 * a / 2 + 37 / 84)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.clipped (3 * a) (-3 * a / 2 + 37 / 84)
  rw [show (-3 * a / 2 + 37 / 84) - (3 * a) = (-9 * a / 2 + 37 / 84) by ring] at r0
  have r1 := rows.clipped (2 * a) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a) = (-a + 2 * w) by ring] at r1
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r1
  have r2 := rows.clipped (-3 * a / 2 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-3 * a / 2 + 37 / 84) = (7 * a / 2 + 2 * w - 37 / 84) by ring] at r2
  rw [max_eq_left (show (7 * a / 2 + 2 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r2
  have r3 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 := rows.growthTwo
  have r5 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r5
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r5
  have r6 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r6
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r6
  have r7 := rows.pure (37 / 84) (2 * a + 2 * w) (2 * a + 2 * w)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r7
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r7
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (2 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (3 : ℝ) * r4 +
      (1 / 3 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7
  exact hbound.trans hcost

theorem o2_middle_cell_5 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 391 / 4000 ≤ a) (hhi : a ≤ 49 / 500)
    (_hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
  exact middle_leaf_1 rows hlo hhi gates

end Erdos361.Row6
