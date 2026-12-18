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
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (85741 * a / 859324 - 288085 * p / 214831 - 58142 * w / 214831 + 153661 / 1288986)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 : P (a - w + 5 / 42) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 : P (a + 2 * w) ≤ P (25 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 : P (-2 * a + 37 / 84) ≤ P (31 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 : P (31 * a / 12) ≤ P (8 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r8 : P (8 * a / 3) ≤ P (6 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r9 : P (6 * a - 9 / 28) ≤ P (2 * a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r10 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r11 := rows.clipped (2 * a) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a) = (-a + 2 * w) by ring] at r11
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r11
  have r12 := rows.zero (a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r13 := rows.zero (-w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r15 := rows.growthTwo
  have r16 := rows.pair (13 * a / 12) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r16
  rw [show (13 * a / 12) + (4 * a + w) - (1 + a) / 2 = (55 * a / 12 + w - 1 / 2) by ring,
    show (13 * a / 12) - a = (a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring,
    max_eq_left (show (55 * a / 12 + w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r16
  have hr17D0 : (if (2 * a) ≤ (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (25 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a) ≤ (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a) ≤ (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(25 * a / 12), (4 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (25 * a / 12) + (4 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (25 * a / 12) by rfl,
        show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (25 * a / 12) by rfl,
    show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(25 * a / 12), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r17
  rw [show (25 * a / 12) - a = (13 * a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r17
  have hr18D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr18D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr18D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr18D0, hr18D1, hr18D2, hr18D3])
  rw [Fin.sum_univ_four] at r18
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r18
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r18
  have hr19D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr19D0, hr19D1, hr19D2])
  rw [Fin.sum_univ_three] at r19
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r19
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r19
  have hr20D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr20D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a - w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr20D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a - w + 5 / 42) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D2, hr20D3])
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r20
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a - w + 5 / 42) - a = (a - w + 5 / 42) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r20
  have hr21D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr21D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr21D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (a - w + 5 / 42) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr21D0, hr21D1, hr21D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r21
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r21
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (a - w + 5 / 42) - a = (-w + 5 / 42) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r21
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (25293 / 429662 : ℝ) * r0 +
      (25293 / 429662 : ℝ) * r1 +
      (25293 / 429662 : ℝ) * r2 +
      (25293 / 429662 : ℝ) * r3 +
      (25293 / 429662 : ℝ) * r4 +
      (58142 / 214831 : ℝ) * r5 +
      (32849 / 214831 : ℝ) * r6 +
      (32849 / 214831 : ℝ) * r7 +
      (32849 / 214831 : ℝ) * r8 +
      (32849 / 214831 : ℝ) * r9 +
      (58142 / 214831 : ℝ) * r10 +
      (288085 / 429662 : ℝ) * r11 +
      (25293 / 429662 : ℝ) * r12 +
      (40405 / 429662 : ℝ) * r13 +
      (181982 / 214831 : ℝ) * r14 +
      (156689 / 214831 : ℝ) * r15 +
      (25293 / 429662 : ℝ) * r16 +
      (25293 / 429662 : ℝ) * r17 +
      (25293 / 214831 : ℝ) * r18 +
      (156689 / 214831 : ℝ) * r19 +
      (32849 / 214831 : ℝ) * r20 +
      (40405 / 429662 : ℝ) * r21
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-557737 * a / 206250 - 8 * p / 5 - 31412 * w / 103125 + 34743 / 87500)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := rows.lip (2 * a) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r1 := rows.lip (10 * a + 3 * w - 37 / 42) (6 * a + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 := rows.lip (6 * a + 2 * w - 37 / 84) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r4 : P (-2 * a + 37 / 84) ≤ P (6 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r5 : P (6 * a - 9 / 28) ≤ P (2 * a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r6 := rows.lip (2 * a - w + 5 / 42) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r7 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r8 := rows.clipped (-5 * a / 2 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-5 * a / 2 + 37 / 84) = (7 * a / 2 + 2 * w - 37 / 84) by ring] at r8
  rw [max_eq_left (show (7 * a / 2 + 2 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r8
  have r9 := rows.clipped (-6 * a - 3 * w + 1) (-5 * a - 5 * w + 1)
  rw [show (-5 * a - 5 * w + 1) - (-6 * a - 3 * w + 1) = (a - 2 * w) by ring] at r9
  rw [max_eq_right (show 0 ≤ (a - 2 * w) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r9
  have r10 := rows.clipped (2 * a) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a) = (-a + 2 * w) by ring] at r10
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r10
  have r11 := rows.clipped (-5 * a - 5 * w + 1) (10 * a + 3 * w - 37 / 42)
  rw [show (10 * a + 3 * w - 37 / 42) - (-5 * a - 5 * w + 1) = (15 * a + 8 * w - 79 / 42) by ring] at r11
  rw [max_eq_left (show (15 * a + 8 * w - 79 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r11
  have r12 := rows.zero (-w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r13 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r14 := rows.growthTwo
  have hr15D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr15D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr15D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr15D0, hr15D1, hr15D2])
  rw [Fin.sum_univ_three] at r15
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r15
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r15
  have hr16D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr16D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr16D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a - w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr16D3 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r16 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a - w + 5 / 42) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr16D0, hr16D1, hr16D2, hr16D3])
  rw [Fin.sum_univ_four] at r16
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r16
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a - w + 5 / 42) - a = (a - w + 5 / 42) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r16
  have hr17D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr17D3 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (a - w + 5 / 42) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr17D0, hr17D1, hr17D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r17
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r17
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (a - w + 5 / 42) - a = (-w + 5 / 42) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (195434 / 309375 : ℝ) * r0 +
      (10787 / 618750 : ℝ) * r1 +
      (10787 / 618750 : ℝ) * r2 +
      (112963 / 618750 : ℝ) * r3 +
      (112963 / 618750 : ℝ) * r4 +
      (112963 / 618750 : ℝ) * r5 +
      (10787 / 618750 : ℝ) * r6 +
      (1 / 5 : ℝ) * r7 +
      (195434 / 309375 : ℝ) * r8 +
      (10787 / 618750 : ℝ) * r9 +
      (52066 / 309375 : ℝ) * r10 +
      (10787 / 618750 : ℝ) * r11 +
      (1 / 5 : ℝ) * r12 +
      (4 / 5 : ℝ) * r13 +
      (4 / 5 : ℝ) * r14 +
      (4 / 5 : ℝ) * r15 +
      (1 / 5 : ℝ) * r16 +
      (1 / 5 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := rows.clipped (2 * a) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a) = (-a + 2 * w) by ring] at r0
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r0
  have r1 := clipped_slope rows.monotone hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (2 * a)) = (-3 * a / 8 + 3 * w / 4) by ring] at r1
  rw [max_eq_left (show (-3 * a / 8 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r1
  have r2 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := rows.growthTwo
  have r4 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r4
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r4
  have hr5D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr5D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr5D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r5 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr5D0, hr5D1, hr5D2])
  rw [Fin.sum_univ_three] at r5
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r5
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r5
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (113 / 835 : ℝ) * r0 +
      (1557 / 835 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (2 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 2 - 5 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := clipped_slope rows.monotone hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (2 * a)) = (-3 * a / 8 + 3 * w / 4) by ring] at r0
  rw [max_eq_left (show (-3 * a / 8 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r0
  have r1 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r2 := rows.growthTwo
  have r3 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r3
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r3
  have hr4D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr4D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr4D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r4 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr4D0, hr4D1, hr4D2])
  rw [Fin.sum_univ_three] at r4
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r4
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r4
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (2 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (2 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (24571 * a / 13974 - 17060 * p / 2329)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := clipped_slope rows.monotone hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (2 * a)) = (-3 * a / 8 + 3 * w / 4) by ring] at r0
  rw [max_eq_left (show (-3 * a / 8 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r0
  have r1 := rows.clipped (3 * a) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (3 * a) = (-a + 2 * w) by ring] at r1
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r1
  have r2 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := rows.growthTwo
  have hr4D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr4D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have hr4D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (3 * a) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    exact ite_eq_left h
  have r4 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (3 * a)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (3 * a) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 2 = (3 * a) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr4D0, hr4D1, hr4D2])
  rw [Fin.sum_univ_three] at r4
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (3 * a)] : Fin 3 → ℝ) 2 = (3 * a) by rfl] at r4
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring] at r4
  have r5 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r5
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r5
  have r6 := rows.pure (37 / 84) (2 * a + 2 * w) (2 * a + 2 * w)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r6
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r6
  have r7 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r7
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r7
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (5939 / 2329 : ℝ) * r0 +
      (524 / 2329 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (6463 / 2329 : ℝ) * r3 +
      (524 / 2329 : ℝ) * r4 +
      (1805 / 6987 : ℝ) * r5 +
      (1805 / 2329 : ℝ) * r6 +
      (1 : ℝ) * r7
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000) (gates : O2MiddleGates a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (11 * a / 6 - 8 * p)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r0 := rows.clipped (2 * a) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a) = (-a + 2 * w) by ring] at r0
  rw [max_eq_left (show (-a + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r0
  have r1 := clipped_slope rows.monotone hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  rw [show (3 / 8) * ((a + 2 * w) - (2 * a)) = (-3 * a / 8 + 3 * w / 4) by ring] at r1
  rw [max_eq_left (show (-3 * a / 8 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]))] at r1
  have r2 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  have r3 := rows.growthTwo
  have r4 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r4
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])),
    add_zero] at r4
  have r5 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r5
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r5
  have r6 := rows.pure (37 / 84) (2 * a + 2 * w) (2 * a + 2 * w)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR])
  simp only [windowMass] at r6
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r6
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1048 / 4175 : ℝ) * r0 +
      (11477 / 4175 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (3 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 / 3 : ℝ) * r5 +
      (1 : ℝ) * r6
  exact hbound.trans hcost

theorem o2_middle_cell_4 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 391 / 4000)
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
