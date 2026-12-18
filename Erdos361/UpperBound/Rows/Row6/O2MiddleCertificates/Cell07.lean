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
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-5 * a / 132 - 7 * p / 11 - 2 * w / 11 + 37 / 308) +
      (1 / 11) * max 0 (113 * a / 12 + 2 * w - 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 : P (5 / 42) ≤ P (-8 * a - 2 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (-8 * a - 2 * w + 1) ≤ P (-3 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (a + 2 * w) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := rows.lip (3 * a + 5 / 42) (-5 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 := rows.lip (53 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 := rows.clipped (-5 * a - 2 * w + 1) (53 * a / 12)
  rw [show (53 * a / 12) - (-5 * a - 2 * w + 1) = (113 * a / 12 + 2 * w - 1) by ring] at r6
  have r7 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.growthTwo
  have hr9D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr9D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr9D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr9D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r9 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr9D0, hr9D1, hr9D2, hr9D3])
  rw [Fin.sum_univ_four] at r9
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r9
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r9
  have hr10D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr10D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr10D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(37 / 84), (37 / 84), (a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 2 = (a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr10D0, hr10D1, hr10D2])
  rw [Fin.sum_univ_three] at r10
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (a + 5 / 42)] : Fin 3 → ℝ) 2 = (a + 5 / 42) by rfl] at r10
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + 5 / 42) - a = (5 / 42) by ring] at r10
  have hr11D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr11D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr11D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr11D0, hr11D1, hr11D2])
  rw [Fin.sum_univ_three] at r11
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r11
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r11
  have hr12D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr12D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr12D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r12 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr12D0, hr12D1, hr12D2])
  rw [Fin.sum_univ_three] at r12
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r12
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r12
  have hr13D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r13
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 11 : ℝ) * r0 +
      (1 / 11 : ℝ) * r1 +
      (6 / 11 : ℝ) * r2 +
      (6 / 11 : ℝ) * r3 +
      (1 / 11 : ℝ) * r4 +
      (1 / 11 : ℝ) * r5 +
      (1 / 11 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (6 / 11 : ℝ) * r8 +
      (3 / 11 : ℝ) * r9 +
      (1 / 11 : ℝ) * r10 +
      (1 / 11 : ℝ) * r11 +
      (6 / 11 : ℝ) * r12 +
      (1 / 11 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-193 * a / 1056 - 8 * p / 11 - 2 * w / 11 + 333 / 2464) +
      (1 / 11) * max 0 (113 * a / 12 + 2 * w - 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (13 * a / 12) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (-10 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (7 * a / 6) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (a + 2 * w) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 := rows.lip (3 * a + 5 / 42) (17 * a / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.lip (53 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 := clipped_slope rows.monotone hL (-13 * a / 4 + 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((5 / 42) - (-13 * a / 4 + 37 / 84)) = (39 * a / 32 - 27 / 224) by ring] at r9
  rw [max_eq_left (show (39 * a / 32 - 27 / 224) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r9
  have r10 := rows.clipped (-5 * a - 2 * w + 1) (53 * a / 12)
  rw [show (53 * a / 12) - (-5 * a - 2 * w + 1) = (113 * a / 12 + 2 * w - 1) by ring] at r10
  have r11 := rows.clipped (17 * a / 4) (-5 * a - 2 * w + 1)
  rw [show (-5 * a - 2 * w + 1) - (17 * a / 4) = (-37 * a / 4 - 2 * w + 1) by ring] at r11
  rw [max_eq_right (show 0 ≤ (-37 * a / 4 - 2 * w + 1) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r11
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.growthTwo
  have hr15D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr15D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr15D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr15D3 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr15D0, hr15D1, hr15D2, hr15D3])
  rw [Fin.sum_univ_four] at r15
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r15
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r15
  have r16 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(a + 5 / 42), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r16
  simp only [windowMass,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (a + 5 / 42) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r16
  rw [show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r16
  have hr17D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r17
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r17
  have hr18D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr18D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r18
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r18
  have hr19D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 11 : ℝ) * r0 +
      (1 / 11 : ℝ) * r1 +
      (1 / 11 : ℝ) * r2 +
      (1 / 11 : ℝ) * r3 +
      (1 / 11 : ℝ) * r4 +
      (6 / 11 : ℝ) * r5 +
      (6 / 11 : ℝ) * r6 +
      (1 / 11 : ℝ) * r7 +
      (1 / 11 : ℝ) * r8 +
      (1 / 11 : ℝ) * r9 +
      (1 / 11 : ℝ) * r10 +
      (1 / 11 : ℝ) * r11 +
      (1 / 11 : ℝ) * r12 +
      (10 / 11 : ℝ) * r13 +
      (6 / 11 : ℝ) * r14 +
      (3 / 11 : ℝ) * r15 +
      (1 / 11 : ℝ) * r16 +
      (1 / 11 : ℝ) * r17 +
      (1 / 11 : ℝ) * r18 +
      (6 / 11 : ℝ) * r19
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (3 * a / 4 - 65 * p / 16 - 45 * w / 256 + 15 / 224) +
      (9 / 16) * max 0 (-17 * a / 6 + 47 / 168) +
      (1413229 / 12842240) * max 0 (-9 * a - 3 * w + 1) +
      (9 / 16) * max 0 (-a + 5 * w / 2)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (25 * a / 12) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (-7 * a / 3 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (13 * a / 6) (2 * a + w / 2) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (17 * a / 6) ≤ P (-19 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-19 * a / 12 + 37 / 84) ≤ P (35 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (35 * a / 12) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 := rows.clipped (2 * a + w / 2) (a + 5 / 42)
  rw [show (a + 5 / 42) - (2 * a + w / 2) = (-a - w / 2 + 5 / 42) by ring] at r9
  rw [max_eq_right (show 0 ≤ (-a - w / 2 + 5 / 42) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r9
  have r10 := rows.clipped (17 * a / 6) (47 / 168)
  rw [show (47 / 168) - (17 * a / 6) = (-17 * a / 6 + 47 / 168) by ring] at r10
  have r11 := rows.clipped (3 * a) (-6 * a - 3 * w + 1)
  rw [show (-6 * a - 3 * w + 1) - (3 * a) = (-9 * a - 3 * w + 1) by ring] at r11
  have r12 := rows.clipped (3 * a + 5 / 42) (4 * a + w / 2)
  rw [show (4 * a + w / 2) - (3 * a + 5 / 42) = (a + w / 2 - 5 / 42) by ring] at r12
  rw [max_eq_left (show (a + w / 2 - 5 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r12
  have r13 := rows.clipped (47 / 168) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (47 / 168) = (2 * a + 2 * w - 47 / 168) by ring] at r13
  rw [max_eq_left (show (2 * a + 2 * w - 47 / 168) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r13
  have r14 := rows.clipped (4 * a + w / 2) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (4 * a + w / 2) = (-a + 5 * w / 2) by ring] at r14
  have r15 := rows.clipped (-6 * a - 3 * w + 1) (17 * a / 6)
  rw [show (17 * a / 6) - (-6 * a - 3 * w + 1) = (53 * a / 6 + 3 * w - 1) by ring] at r15
  rw [max_eq_left (show (53 * a / 6 + 3 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r15
  have r16 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r17 := rows.growthTwo
  have r18 := rows.growthThree
  have hr19D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr19D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr19D0, hr19D1, hr19D2])
  rw [Fin.sum_univ_three] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r19
  have hr20D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr20D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr20D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr20D0, hr20D1, hr20D2])
  rw [Fin.sum_univ_three] at r20
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r20
  have hr21D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr21D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr21D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr21D0, hr21D1, hr21D2])
  rw [Fin.sum_univ_three] at r21
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r21
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r21
  have hr22D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r22
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r22
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (9 / 16 : ℝ) * r0 +
      (9 / 16 : ℝ) * r1 +
      (9 / 16 : ℝ) * r2 +
      (9 / 16 : ℝ) * r3 +
      (9 / 16 : ℝ) * r4 +
      (5810531 / 12842240 : ℝ) * r5 +
      (5810531 / 12842240 : ℝ) * r6 +
      (5810531 / 12842240 : ℝ) * r7 +
      (5810531 / 12842240 : ℝ) * r8 +
      (9 / 16 : ℝ) * r9 +
      (9 / 16 : ℝ) * r10 +
      (1413229 / 12842240 : ℝ) * r11 +
      (9 / 16 : ℝ) * r12 +
      (9 / 16 : ℝ) * r13 +
      (9 / 16 : ℝ) * r14 +
      (1413229 / 12842240 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (9 / 16 : ℝ) * r17 +
      (9 / 16 : ℝ) * r18 +
      (7 / 16 : ℝ) * r19 +
      (1 / 8 : ℝ) * r20 +
      (9 / 16 : ℝ) * r21 +
      (3 / 16 : ℝ) * r22
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-179 * a / 456 - 30 * p / 19 - 15 * w / 38 + 545 / 3192) +
      (4 / 19) * max 0 (23 * a / 16 + 15 * w / 8 - 47 / 224) +
      (31759 / 5718810) * max 0 (-17 * a / 6 + 47 / 168) +
      (31759 / 5718810) * max 0 (-9 * a - 3 * w + 1) +
      (4 / 19) * max 0 (17 * a / 6 - 47 / 168) +
      (5 / 19) * max 0 (3 * w - 5 / 42)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (13 * a / 12) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (-9 * a + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 := hL (25 * a / 12) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 := hL (-8 * a + 1) (a + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := hL (-13 * a / 6 + 37 / 84) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (2 * a + 2 * w) ≤ P (-19 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 : P (-19 * a / 12 + 37 / 84) ≤ P (35 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 : P (35 * a / 12) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := rows.lip (13 * a / 3) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.lip (53 * a / 12) (2 * a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r15 := rows.lip (2 * a + 6 / 25) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r16 := clipped_slope rows.monotone hL (-6 * a - 5 * w + 1) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((-13 * a / 6 + 37 / 84) - (-6 * a - 5 * w + 1)) = (23 * a / 16 + 15 * w / 8 - 47 / 224) by ring] at r16
  have r17 := rows.clipped (17 * a / 6) (47 / 168)
  rw [show (47 / 168) - (17 * a / 6) = (-17 * a / 6 + 47 / 168) by ring] at r17
  have r18 := rows.clipped (3 * a) (-6 * a - 3 * w + 1)
  rw [show (-6 * a - 3 * w + 1) - (3 * a) = (-9 * a - 3 * w + 1) by ring] at r18
  have r19 := rows.clipped (3 * a / 2 + 47 / 168) (13 * a / 3)
  rw [show (13 * a / 3) - (3 * a / 2 + 47 / 168) = (17 * a / 6 - 47 / 168) by ring] at r19
  have r20 := clipped_slope rows.monotone hL (-29 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((-6 * a - 5 * w + 1) - (-29 * a / 12 + 37 / 84)) = (-43 * a / 32 - 15 * w / 8 + 47 / 224) by ring] at r20
  rw [max_eq_right (show 0 ≤ (-43 * a / 32 - 15 * w / 8 + 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r20
  have r21 := rows.clipped (47 / 168) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (47 / 168) = (2 * a + 2 * w - 47 / 168) by ring] at r21
  rw [max_eq_left (show (2 * a + 2 * w - 47 / 168) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r21
  have r22 := rows.clipped (4 * a + w) (53 * a / 12)
  rw [show (53 * a / 12) - (4 * a + w) = (5 * a / 12 - w) by ring] at r22
  rw [max_eq_right (show 0 ≤ (5 * a / 12 - w) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r22
  have r23 := rows.clipped (3 * a + 5 / 42) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a + 5 / 42) = (3 * w - 5 / 42) by ring] at r23
  have r24 := rows.clipped (-6 * a - 3 * w + 1) (17 * a / 6)
  rw [show (17 * a / 6) - (-6 * a - 3 * w + 1) = (53 * a / 6 + 3 * w - 1) by ring] at r24
  rw [max_eq_left (show (53 * a / 6 + 3 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r24
  have r25 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r27 := rows.growthTwo
  have r28 := rows.growthThree
  have r29 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r29
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r29
  have hr30D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr30D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr30D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r30 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr30D0, hr30D1, hr30D2])
  rw [Fin.sum_univ_three] at r30
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r30
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r30
  have r31 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(a + 5 / 42), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r31
  simp only [windowMass,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (a + 5 / 42) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r31
  rw [show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r31
  have r32 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r32
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (3 * a / 2 + 47 / 168) by rfl,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] at r32
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r32
  have hr33D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr33D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr33D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r33 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr33D0, hr33D1, hr33D2])
  rw [Fin.sum_univ_three] at r33
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r33
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r33
  have hr34D0 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr34D1 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr34D2 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (a / 2 + 47 / 168) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r34 := rows.denseThree hD ![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (37 / 84) + (a / 2 + 47 / 168) + (a / 2 + 47 / 168) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
        show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (a / 2 + 47 / 168) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr34D0, hr34D1, hr34D2])
  rw [Fin.sum_univ_three] at r34
  simp only [windowMass,
    show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
    show (![(37 / 84), (a / 2 + 47 / 168), (a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (a / 2 + 47 / 168) by rfl] at r34
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring] at r34
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4 / 19 : ℝ) * r0 +
      (4 / 19 : ℝ) * r1 +
      (4 / 19 : ℝ) * r2 +
      (4 / 19 : ℝ) * r3 +
      (5 / 19 : ℝ) * r4 +
      (1 / 19 : ℝ) * r5 +
      (1 / 19 : ℝ) * r6 +
      (1 / 19 : ℝ) * r7 +
      (4 / 19 : ℝ) * r8 +
      (1473191 / 5718810 : ℝ) * r9 +
      (1473191 / 5718810 : ℝ) * r10 +
      (1473191 / 5718810 : ℝ) * r11 +
      (1473191 / 5718810 : ℝ) * r12 +
      (4 / 19 : ℝ) * r13 +
      (4 / 19 : ℝ) * r14 +
      (4 / 19 : ℝ) * r15 +
      (4 / 19 : ℝ) * r16 +
      (31759 / 5718810 : ℝ) * r17 +
      (31759 / 5718810 : ℝ) * r18 +
      (4 / 19 : ℝ) * r19 +
      (4 / 19 : ℝ) * r20 +
      (31759 / 5718810 : ℝ) * r21 +
      (4 / 19 : ℝ) * r22 +
      (5 / 19 : ℝ) * r23 +
      (31759 / 5718810 : ℝ) * r24 +
      (4 / 19 : ℝ) * r25 +
      (15 / 19 : ℝ) * r26 +
      (5 / 19 : ℝ) * r27 +
      (5 / 19 : ℝ) * r28 +
      (13 / 38 : ℝ) * r29 +
      (5 / 19 : ℝ) * r30 +
      (4 / 19 : ℝ) * r31 +
      (2 / 19 : ℝ) * r32 +
      (5 / 19 : ℝ) * r33 +
      (2 / 19 : ℝ) * r34
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-61 * a / 96 - 7 * p / 3 - w / 4 + 131 / 672) +
      (1 / 3) * max 0 (113 * a / 32 + 3 * w / 4 - 3 / 8) +
      (67723 / 451485) * max 0 (-9 * a - 3 * w + 1) +
      (1 / 3) * max 0 (3 * w - 5 / 42)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (13 * a / 12) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (-9 * a + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 := hL (-6 * a - 5 * w + 1) (-7 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 := hL (29 * a / 12) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (2 * a + 2 * w) ≤ P (-19 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 : P (-19 * a / 12 + 37 / 84) ≤ P (35 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (35 * a / 12) ≤ P (-3 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 : P (-3 * a / 2 + 37 / 84) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 := clipped_slope rows.monotone hL (-7 * a - 2 * w + 1) (29 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((29 * a / 12) - (-7 * a - 2 * w + 1)) = (113 * a / 32 + 3 * w / 4 - 3 / 8) by ring] at r11
  have r12 := rows.clipped (3 * a) (-6 * a - 3 * w + 1)
  rw [show (-6 * a - 3 * w + 1) - (3 * a) = (-9 * a - 3 * w + 1) by ring] at r12
  have r13 := clipped_slope rows.monotone hL (-29 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [show (3 / 8) * ((-6 * a - 5 * w + 1) - (-29 * a / 12 + 37 / 84)) = (-43 * a / 32 - 15 * w / 8 + 47 / 224) by ring] at r13
  rw [max_eq_right (show 0 ≤ (-43 * a / 32 - 15 * w / 8 + 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r13
  have r14 := rows.clipped (-6 * a - 3 * w + 1) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-6 * a - 3 * w + 1) = (8 * a + 5 * w - 1) by ring] at r14
  rw [max_eq_left (show (8 * a + 5 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r14
  have r15 := rows.clipped (3 * a + 5 / 42) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a + 5 / 42) = (3 * w - 5 / 42) by ring] at r15
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r17 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r18 := rows.growthTwo
  have r19 := rows.growthThree
  have r20 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r20
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r20
  have hr21D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr21D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr21D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (3 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (3 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr21D0, hr21D1, hr21D2])
  rw [Fin.sum_univ_three] at r21
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (3 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (3 * a + 5 / 42) by rfl] at r21
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r21
  have hr22D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr22D0, hr22D1, hr22D2])
  rw [Fin.sum_univ_three] at r22
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 5 / 42)] : Fin 3 → ℝ) 2 = (2 * a + 5 / 42) by rfl] at r22
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring] at r22
  have r23 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(a + 5 / 42), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r23
  simp only [windowMass,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (a + 5 / 42) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r23
  rw [show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r23
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 3 : ℝ) * r0 +
      (1 / 3 : ℝ) * r1 +
      (1 / 3 : ℝ) * r2 +
      (1 / 3 : ℝ) * r3 +
      (1 / 3 : ℝ) * r4 +
      (1 / 3 : ℝ) * r5 +
      (1 / 3 : ℝ) * r6 +
      (82772 / 451485 : ℝ) * r7 +
      (82772 / 451485 : ℝ) * r8 +
      (82772 / 451485 : ℝ) * r9 +
      (82772 / 451485 : ℝ) * r10 +
      (1 / 3 : ℝ) * r11 +
      (67723 / 451485 : ℝ) * r12 +
      (1 / 3 : ℝ) * r13 +
      (67723 / 451485 : ℝ) * r14 +
      (1 / 3 : ℝ) * r15 +
      (1 / 3 : ℝ) * r16 +
      (2 / 3 : ℝ) * r17 +
      (1 / 3 : ℝ) * r18 +
      (1 / 3 : ℝ) * r19 +
      (1 / 3 : ℝ) * r20 +
      (1 / 3 : ℝ) * r21 +
      (1 / 3 : ℝ) * r22 +
      (1 / 3 : ℝ) * r23
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a - 36 * w / 53 + 47 / 371))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-76 * a / 311 - 76 * p / 311 + 663 / 4976)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 := hL (a) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 := hL (-41 * a / 12 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 := hL (13 * a / 12) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 := hL (-9 * a + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (a + 2 * w) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (-31 * a / 12 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (23 * a / 12) ≤ P (-5 * a / 2 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (-5 * a / 2 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := hL (2 * a) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 := hL (-29 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 := hL (25 * a / 12) (-8 * a + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 := hL (-8 * a + 1) (a + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 := hL (a + 5 / 42) (9 * a / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := hL (9 * a / 4) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := hL (-13 * a / 6 + 37 / 84) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r15 := rows.lip (3 * a / 2 + 47 / 168) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r16 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r17 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r19 := rows.growthTwo
  have r20 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.rankThree ![2, 2, 3] (Or.inr rfl) ![(a / 2 + 47 / 168), (a / 2 + 47 / 168), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r21
  simp only [windowMass,
    show (![(a / 2 + 47 / 168), (a / 2 + 47 / 168), (37 / 84)] : Fin 3 → ℝ) 0 = (a / 2 + 47 / 168) by rfl,
    show (![(a / 2 + 47 / 168), (a / 2 + 47 / 168), (37 / 84)] : Fin 3 → ℝ) 1 = (a / 2 + 47 / 168) by rfl,
    show (![(a / 2 + 47 / 168), (a / 2 + 47 / 168), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r21
  rw [show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r21
  have r22 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(a + 5 / 42), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r22
  simp only [windowMass,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (a + 5 / 42) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(a + 5 / 42), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r22
  rw [show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r22
  have r23 := rows.rankThree ![1, 3, 3] (Or.inl rfl) ![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by intro i; fin_cases i <;> norm_num <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by simp [Fin.sum_univ_three]; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  rw [Fin.sum_univ_three] at r23
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 1 = (3 * a / 2 + 47 / 168) by rfl,
    show (![(-2 * a + 37 / 84), (3 * a / 2 + 47 / 168), (3 * a / 2 + 47 / 168)] : Fin 3 → ℝ) 2 = (3 * a / 2 + 47 / 168) by rfl] at r23
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r23
  have r24 := rows.pair (-a + 37 / 84) (2 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r24
  rw [show (-a + 37 / 84) + (2 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (2 * a) - a = (a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r24
  have r25 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r25
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r25
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (77 / 622 : ℝ) * r0 +
      (77 / 622 : ℝ) * r1 +
      (77 / 622 : ℝ) * r2 +
      (77 / 622 : ℝ) * r3 +
      (77 / 311 : ℝ) * r4 +
      (77 / 311 : ℝ) * r5 +
      (77 / 311 : ℝ) * r6 +
      (77 / 311 : ℝ) * r7 +
      (235 / 622 : ℝ) * r8 +
      (235 / 622 : ℝ) * r9 +
      (235 / 622 : ℝ) * r10 +
      (235 / 622 : ℝ) * r11 +
      (156 / 311 : ℝ) * r12 +
      (156 / 311 : ℝ) * r13 +
      (156 / 311 : ℝ) * r14 +
      (156 / 311 : ℝ) * r15 +
      (156 / 311 : ℝ) * r16 +
      (156 / 311 : ℝ) * r17 +
      (155 / 311 : ℝ) * r18 +
      (77 / 311 : ℝ) * r19 +
      (25 / 622 : ℝ) * r20 +
      (78 / 311 : ℝ) * r21 +
      (77 / 622 : ℝ) * r22 +
      (78 / 311 : ℝ) * r23 +
      (235 / 622 : ℝ) * r24 +
      (77 / 311 : ℝ) * r25
  exact hbound.trans hcost

private theorem middle_leaf_7 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_8 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_9 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_10 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_11 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_12 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : 0 ≤ (-a - 5 * w / 8 + 1 / 8))
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

private theorem middle_leaf_13 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_14 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_15 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_16 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_17 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_18 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : 0 ≤ (a - 9 / 91))
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_19 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_20 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_21 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_22 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_23 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_24 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a + w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

private theorem middle_leaf_25 (_rows : O2MiddleRows P a p w)
    (_hlo : 393 / 4000 ≤ a) (_hhi : a ≤ 8 / 81) (gates : O2MiddleGates a p w)
    (_hc0 : (-a - 36 * w / 53 + 47 / 371) ≤ 0)
    (_hc1 : (-a - 5 * w / 8 + 1 / 8) ≤ 0)
    (_hc2 : (a - 9 / 91) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (3 * a + w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]

theorem o2_middle_cell_7 (rows : O2MiddleRows P a p w)
    (gates : O2MiddleGates a p w)
    (hlo : 393 / 4000 ≤ a) (hhi : a ≤ 8 / 81)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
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
              · exact middle_leaf_12 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree4
              · exact middle_leaf_11 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree3 hDthree4
            · exact middle_leaf_10 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree2 hDthree3
          · exact middle_leaf_9 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree1 hDthree2
        · exact middle_leaf_8 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hLthree0 hDthree1
      · exact middle_leaf_7 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) hcut1 hDthree0
    · by_cases hcut2 : 0 ≤ (a - 9 / 91)
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
              · rcases hsplit (3 * a) with hLthree4 | hDthree4
                · exact middle_leaf_18 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hLthree4
                · exact middle_leaf_17 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hLthree3 hDthree4
              · exact middle_leaf_16 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hLthree2 hDthree3
            · exact middle_leaf_15 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hLthree1 hDthree2
          · exact middle_leaf_14 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hLthree0 hDthree1
        · exact middle_leaf_13 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) hcut2 hDthree0
      · rcases hsplit (2 * a) with hLthree0 | hDthree0
        · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
          · rcases hsplit (6 / 25) with hLthree2 | hDthree2
            · rcases hsplit (2 * a + 2 * w) with hLthree3 | hDthree3
              · rcases hsplit (3 * a) with hLthree4 | hDthree4
                · rcases hsplit (3 * a + w) with hLthree5 | hDthree5
                  · exact middle_leaf_25 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree5
                  · exact middle_leaf_24 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree4 hDthree5
                · exact middle_leaf_23 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree3 hDthree4
              · exact middle_leaf_22 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree2 hDthree3
            · exact middle_leaf_21 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree1 hDthree2
          · exact middle_leaf_20 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hLthree0 hDthree1
        · exact middle_leaf_19 rows hlo hhi gates (le_of_lt (lt_of_not_ge hcut0)) (le_of_lt (lt_of_not_ge hcut1)) (le_of_lt (lt_of_not_ge hcut2)) hDthree0

end Erdos361.Row6
