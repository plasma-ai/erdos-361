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
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 : P (a + 2 * w) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 : P (35 * a / 12) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r5
  rw [max_eq_left (show (-11 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r5
  have r6 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 := rows.growthTwo
  have hr8D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr8D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr8D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r8 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr8D0, hr8D1, hr8D2])
  rw [Fin.sum_univ_three] at r8
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r8
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r8
  have r9 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r9
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r9
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (631 / 1643 : ℝ) * r2 +
      (1012 / 1643 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1012 / 1643 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (2 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 : P (23 * a / 12) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 := clipped_slope rows.monotone hL (23 * a / 12) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (23 * a / 12)) = (-11 * a / 32 + 3 * w / 4) by ring] at r4
  rw [max_eq_left (show (-11 * a / 32 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r4
  have r5 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 := rows.growthTwo
  have hr7D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr7D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr7D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r7 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr7D0, hr7D1, hr7D2])
  rw [Fin.sum_univ_three] at r7
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r7
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r7
  have r8 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r8
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r8
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (2 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 : P (23 * a / 12) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := rows.clipped (23 * a / 12) (a + 2 * w)
  rw [show (a + 2 * w) - (23 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r3
  rw [max_eq_left (show (-11 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r3
  have r4 := clipped_slope rows.monotone hL (23 * a / 12) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (23 * a / 12)) = (-11 * a / 32 + 3 * w / 4) by ring] at r4
  rw [max_eq_left (show (-11 * a / 32 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r4
  have r5 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 := rows.growthTwo
  have hr7D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr7D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr7D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r7 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr7D0, hr7D1, hr7D2])
  rw [Fin.sum_univ_three] at r7
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r7
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r7
  have r8 := rows.pair (-2 * a + 37 / 84) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r8
  rw [show (-2 * a + 37 / 84) + (-3 * a / 2 + 37 / 84) - (1 + a) / 2 = (-4 * a + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-3 * a / 2 + 37 / 84) - a = (-5 * a / 2 + 37 / 84) by ring,
    max_eq_left (show (-4 * a + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r8
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (2 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (3167 / 8215 : ℝ) * r3 +
      (5048 / 8215 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (2 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-125251 * a / 447807 - 2786135 * p / 447807 - 140320 * w / 447807 + 1504401167 / 7523157600) +
      (58255 / 447807) * max 0 (3 * w - 5 / 42)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 := hL (13 * a / 12) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 : P (a + 2 * w) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 := hL (25 * a / 12) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r8 := hL (-7 * a / 3 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r9 := hL (13 * a / 6) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r10 := hL (-8 * a + 1) (a + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r11 := hL (a + 5 / 42) (-9 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r12 := hL (-9 * a / 4 + 37 / 84) (9 * a / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r13 := hL (9 * a / 4) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r14 := hL (-7 * a - 2 * w + 1) (6 / 25) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r15 := hL (-13 * a / 6 + 37 / 84) (7 * a / 3) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r16 := hL (7 * a / 3) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r17 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r18 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r19 : P (3 * a + w) ≤ P (-a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r20 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r21 := rows.clipped (6 / 25) (2 * a + w)
  rw [show (2 * a + w) - (6 / 25) = (2 * a + w - 6 / 25) by ring] at r21
  rw [max_eq_left (show (2 * a + w - 6 / 25) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r21
  have r22 := rows.clipped (3 * a / 2 + 47 / 168) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a / 2 + 47 / 168) = (3 * a / 2 + 3 * w - 47 / 168) by ring] at r22
  rw [max_eq_left (show (3 * a / 2 + 3 * w - 47 / 168) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r22
  have r23 := clipped_slope rows.monotone hL (-8 * a + 1) (-7 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((-7 * a - 2 * w + 1) - (-8 * a + 1)) = (3 * a / 8 - 3 * w / 4) by ring] at r23
  rw [max_eq_right (show 0 ≤ (3 * a / 8 - 3 * w / 4) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r23
  have r24 := rows.clipped (3 * a + 5 / 42) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a + 5 / 42) = (3 * w - 5 / 42) by ring] at r24
  have r25 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r27 := rows.growthTwo
  have r28 := rows.growthThree
  have r29 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r29
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r29
  have hr30D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr30D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr30D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r30 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr30D0, hr30D1, hr30D2])
  rw [Fin.sum_univ_three] at r30
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r30
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r30
  have hr31D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr31D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr31D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r31 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr31D0, hr31D1, hr31D2])
  rw [Fin.sum_univ_three] at r31
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r31
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r31
  have hr32D0 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr32D1 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr32D2 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r32 := rows.denseThree hD ![(2 * a + 2 * w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (2 * a + 2 * w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr32D0, hr32D1, hr32D2])
  rw [Fin.sum_univ_three] at r32
  simp only [windowMass,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r32
  rw [show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r32
  have r33 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(-7 * a / 3 + 37 / 84), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [Fin.sum_univ_three] at r33
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r33
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r33
  have hr34D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr34D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr34D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (3 * a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r34 := rows.denseThree hD ![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (a / 2 + 47 / 168) + (3 * a / 2 + 47 / 168) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr34D0, hr34D1, hr34D2])
  rw [Fin.sum_univ_three] at r34
  simp only [windowMass,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] at r34
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r34
  have hr35D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr35D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr35D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r35 := rows.denseThree hD ![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (2 * a + 2 * w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr35D0, hr35D1, hr35D2])
  rw [Fin.sum_univ_three] at r35
  simp only [windowMass,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r35
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r35
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (124616 / 447807 : ℝ) * r0 +
      (124616 / 447807 : ℝ) * r1 +
      (124616 / 447807 : ℝ) * r2 +
      (463511 / 447807 : ℝ) * r3 +
      (463511 / 447807 : ℝ) * r4 +
      (63659 / 149269 : ℝ) * r5 +
      (63659 / 149269 : ℝ) * r6 +
      (63659 / 149269 : ℝ) * r7 +
      (315593 / 447807 : ℝ) * r8 +
      (315593 / 447807 : ℝ) * r9 +
      (63659 / 149269 : ℝ) * r10 +
      (132722 / 447807 : ℝ) * r11 +
      (132722 / 447807 : ℝ) * r12 +
      (132722 / 447807 : ℝ) * r13 +
      (124616 / 447807 : ℝ) * r14 +
      (132722 / 447807 : ℝ) * r15 +
      (132722 / 447807 : ℝ) * r16 +
      (63659 / 149269 : ℝ) * r17 +
      (63659 / 149269 : ℝ) * r18 +
      (15704 / 447807 : ℝ) * r19 +
      (140320 / 447807 : ℝ) * r20 +
      (124616 / 447807 : ℝ) * r21 +
      (132722 / 447807 : ℝ) * r22 +
      (124616 / 447807 : ℝ) * r23 +
      (58255 / 447807 : ℝ) * r24 +
      (124616 / 447807 : ℝ) * r25 +
      (323191 / 447807 : ℝ) * r26 +
      (654488 / 447807 : ℝ) * r27 +
      (63659 / 149269 : ℝ) * r28 +
      (323191 / 447807 : ℝ) * r29 +
      (58255 / 447807 : ℝ) * r30 +
      (58255 / 447807 : ℝ) * r31 +
      (124616 / 447807 : ℝ) * r32 +
      (124616 / 447807 : ℝ) * r33 +
      (132722 / 447807 : ℝ) * r34 +
      (15704 / 447807 : ℝ) * r35
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (232405 * a / 1632528 - 10 * p / 3 - 1352 * w / 34011 + 5621339 / 45710784)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 := hL (13 * a / 12) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := hL (-10 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 := hL (7 * a / 6) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 := hL (-9 * a + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r8 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r9 := hL (25 * a / 12) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r10 := hL (-7 * a / 3 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r11 := hL (13 * a / 6) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r12 := hL (-8 * a + 1) (a + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r13 := hL (a + 5 / 42) (-9 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r14 := hL (-9 * a / 4 + 37 / 84) (9 * a / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r15 := hL (9 * a / 4) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r16 := hL (-13 * a / 6 + 37 / 84) (7 * a / 3) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r17 := hL (7 * a / 3) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r18 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r19 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r20 := rows.lip (3 * a / 2 + 47 / 168) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r22 := clipped_slope rows.monotone hL (-7 * a - 2 * w + 1) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((-13 * a / 6 + 37 / 84) - (-7 * a - 2 * w + 1)) = (29 * a / 16 + 3 * w / 4 - 47 / 224) by ring] at r22
  rw [max_eq_left (show (29 * a / 16 + 3 * w / 4 - 47 / 224) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r22
  have r23 := rows.clipped (3 * a / 2 + 47 / 168) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a / 2 + 47 / 168) = (3 * a / 2 + 3 * w - 47 / 168) by ring] at r23
  rw [max_eq_left (show (3 * a / 2 + 3 * w - 47 / 168) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r23
  have r24 := clipped_slope rows.monotone hL (-8 * a + 1) (-7 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((-7 * a - 2 * w + 1) - (-8 * a + 1)) = (3 * a / 8 - 3 * w / 4) by ring] at r24
  rw [max_eq_right (show 0 ≤ (3 * a / 8 - 3 * w / 4) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r24
  have r25 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r27 := rows.growthTwo
  have r28 := rows.growthThree
  have r29 := rows.pair (-2 * a + 37 / 84) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r29
  rw [show (-2 * a + 37 / 84) + (-3 * a / 2 + 37 / 84) - (1 + a) / 2 = (-4 * a + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-3 * a / 2 + 37 / 84) - a = (-5 * a / 2 + 37 / 84) by ring,
    max_eq_left (show (-4 * a + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r29
  have r30 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(a + 5 / 42), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [Fin.sum_univ_three] at r30
  simp only [windowMass,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (a + 5 / 42) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r30
  rw [show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r30
  have hr31D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr31D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr31D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (3 * a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r31 := rows.denseThree hD ![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (a / 2 + 47 / 168) + (3 * a / 2 + 47 / 168) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
        show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr31D0, hr31D1, hr31D2])
  rw [Fin.sum_univ_three] at r31
  simp only [windowMass,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
    show (![(-a + 37 / 84), (a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] at r31
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r31
  have r32 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r32
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r32
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 3 : ℝ) * r0 +
      (1 / 3 : ℝ) * r1 +
      (1 / 3 : ℝ) * r2 +
      (1 / 3 : ℝ) * r3 +
      (1 / 3 : ℝ) * r4 +
      (1 / 3 : ℝ) * r5 +
      (2 / 3 : ℝ) * r6 +
      (2 / 9 : ℝ) * r7 +
      (2 / 9 : ℝ) * r8 +
      (2 / 9 : ℝ) * r9 +
      (2 / 9 : ℝ) * r10 +
      (2 / 9 : ℝ) * r11 +
      (17266 / 102033 : ℝ) * r12 +
      (51277 / 102033 : ℝ) * r13 +
      (51277 / 102033 : ℝ) * r14 +
      (51277 / 102033 : ℝ) * r15 +
      (5 / 9 : ℝ) * r16 +
      (5 / 9 : ℝ) * r17 +
      (8 / 9 : ℝ) * r18 +
      (2 / 9 : ℝ) * r19 +
      (1 / 3 : ℝ) * r20 +
      (1 / 3 : ℝ) * r21 +
      (5408 / 102033 : ℝ) * r22 +
      (2 / 9 : ℝ) * r23 +
      (5408 / 102033 : ℝ) * r24 +
      (1 / 3 : ℝ) * r25 +
      (2 / 3 : ℝ) * r26 +
      (8 / 9 : ℝ) * r27 +
      (2 / 9 : ℝ) * r28 +
      (2 / 3 : ℝ) * r29 +
      (1 / 3 : ℝ) * r30 +
      (5 / 9 : ℝ) * r31 +
      (1 / 27 : ℝ) * r32
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (a / 3 - p + 37 / 448)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 := hL (25 * a / 12) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := hL (-7 * a / 3 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 := hL (13 * a / 6) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 := hL (-7 * a - 2 * w + 1) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 : P (2 * a + 2 * w) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 : P (35 * a / 12) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r8 := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r8
  rw [max_eq_left (show (-11 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r8
  have r9 := clipped_slope rows.monotone hL (-8 * a + 1) (-7 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((-7 * a - 2 * w + 1) - (-8 * a + 1)) = (3 * a / 8 - 3 * w / 4) by ring] at r9
  rw [max_eq_right (show 0 ≤ (3 * a / 8 - 3 * w / 4) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r9
  have r10 := rows.zero (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r12 := rows.growthTwo
  have r13 := rows.pair (-2 * a + 37 / 84) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r13
  rw [show (-2 * a + 37 / 84) + (-3 * a / 2 + 37 / 84) - (1 + a) / 2 = (-4 * a + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-3 * a / 2 + 37 / 84) - a = (-5 * a / 2 + 37 / 84) by ring,
    max_eq_left (show (-4 * a + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r13
  have r14 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r14
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r14
  have r15 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(-5 * a / 2 + 37 / 84), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [Fin.sum_univ_three] at r15
  simp only [windowMass,
    show (![(-5 * a / 2 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-5 * a / 2 + 37 / 84) by rfl,
    show (![(-5 * a / 2 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-5 * a / 2 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r15
  rw [show (-5 * a / 2 + 37 / 84) - a = (-7 * a / 2 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r15
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 2 : ℝ) * r0 +
      (1 / 2 : ℝ) * r1 +
      (1 / 2 : ℝ) * r2 +
      (1 / 2 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (1 / 2 : ℝ) * r5 +
      (6191 / 16430 : ℝ) * r6 +
      (1012 / 8215 : ℝ) * r7 +
      (1012 / 8215 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 / 2 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11 +
      (1 / 2 : ℝ) * r12 +
      (1 / 2 : ℝ) * r13 +
      (1 / 3 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15
  exact hbound.trans hcost

theorem o2_middle_cell_6 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 393 / 4000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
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

end Erdos361.Row6
