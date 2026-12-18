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


namespace O2MiddleCertificatesCell02

set_option maxHeartbeats 1000000 in
theorem middle_leaf_92 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (234222832 * a / 280435857 - 37061660 * p / 93478619 - 4859792 * w / 93478619 + 9198892 / 280435857)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 : P (-3 * a + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 : P (19 * a / 12) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 : P (5 * a / 3) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 : P (a - w + 5 / 42) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 : P (-17 * a / 6 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 : P (11 * a / 6) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 : P (23 * a / 12) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r8 : P (31 * a / 12) ≤ P (2 * a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r9 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r10 := rows.clipped (55 * a / 12) (37 / 84)
  rw [show (37 / 84) - (55 * a / 12) = (-55 * a / 12 + 37 / 84) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-55 * a / 12 + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r10
  have r11 := rows.clipped (-29 * a / 12 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-29 * a / 12 + 37 / 84) = (41 * a / 12 + 2 * w - 37 / 84) by ring] at r11
  rw [max_eq_left (show (41 * a / 12 + 2 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r11
  have r12 := rows.clipped (25 * a / 12) (a + 2 * w)
  rw [show (a + 2 * w) - (25 * a / 12) = (-13 * a / 12 + 2 * w) by ring] at r12
  rw [max_eq_left (show (-13 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r12
  have r13 := rows.zero (a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r14 := rows.zero (-53 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r15 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r16 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r19 := rows.growthTwo
  have hr20D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr20D3 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r20
  have hr21D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr21D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr21D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr21D0, hr21D1, hr21D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r21
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r21
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r21
  have hr22D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr22D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr22D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r22
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r22
  have r23 := rows.pair (-41 * a / 12 + 37 / 84) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r23
  rw [show (-41 * a / 12 + 37 / 84) + (55 * a / 12) - (1 + a) / 2 = (2 * a / 3 - 5 / 84) by ring,
    show (-41 * a / 12 + 37 / 84) - a = (-53 * a / 12 + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring,
    max_eq_right (show 0 ≤ (2 * a / 3 - 5 / 84) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r23
  have hr24D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr24D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr24D1, hr24D2, hr24D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r24
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r24
  have hr25D0 : (if (2 * a) ≤ (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-29 * a / 12 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr25D1 : (if (2 * a) ≤ (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr25D2 : (if (2 * a) ≤ (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r25 := rows.denseThree hD ![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-29 * a / 12 + 37 / 84) + (4 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-29 * a / 12 + 37 / 84) by rfl,
        show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr25D0, hr25D1, hr25D2])
  rw [Fin.sum_univ_three] at r25
  simp only [windowMass,
    show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-29 * a / 12 + 37 / 84) by rfl,
    show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(-29 * a / 12 + 37 / 84), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r25
  rw [show (-29 * a / 12 + 37 / 84) - a = (-41 * a / 12 + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r25
  have r26 := rows.pair (37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r26
  rw [show (37 / 84) + (13 * a / 12) - (1 + a) / 2 = (7 * a / 12 - 5 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (13 * a / 12) - a = (a / 12) by ring,
    max_eq_left (show (7 * a / 12 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])),
    add_zero] at r26
  have hr27D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr27D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr27D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r27 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr27D0, hr27D1, hr27D2])
  rw [Fin.sum_univ_three] at r27
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r27
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r27
  have hr28D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr28D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr28D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (25 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r28 := rows.denseThree hD ![(37 / 84), (37 / 84), (25 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (25 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr28D0, hr28D1, hr28D2])
  rw [Fin.sum_univ_three] at r28
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] at r28
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (25 * a / 12) - a = (13 * a / 12) by ring] at r28
  have hr29D0 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr29D1 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr29D2 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr29D3 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r29 := rows.denseThree hD ![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (31 * a / 12) + (31 * a / 12) + (31 * a / 12) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr29D0, hr29D1, hr29D2, hr29D3])
  rw [Fin.sum_univ_four] at r29
  simp only [windowMass,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r29
  rw [show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r29
  have hr30D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr30D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr30D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r30 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (43 * a / 12) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr30D1, hr30D2, hr30D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r30
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] at r30
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r30
  have hr31D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr31D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr31D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a - w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr31D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r31 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a - w + 5 / 42) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr31D0, hr31D1, hr31D2, hr31D3])
  rw [Fin.sum_univ_four] at r31
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r31
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a - w + 5 / 42) - a = (a - w + 5 / 42) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r31
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (14716120 / 93478619 : ℝ) * r0 +
      (661839 / 186957238 : ℝ) * r1 +
      (30094079 / 186957238 : ℝ) * r2 +
      (4197953 / 186957238 : ℝ) * r3 +
      (30094079 / 186957238 : ℝ) * r4 +
      (4197953 / 186957238 : ℝ) * r5 +
      (30094079 / 186957238 : ℝ) * r6 +
      (4197953 / 186957238 : ℝ) * r7 +
      (4197953 / 186957238 : ℝ) * r8 +
      (4859792 / 93478619 : ℝ) * r9 +
      (2429896 / 93478619 : ℝ) * r10 +
      (2429896 / 93478619 : ℝ) * r11 +
      (14716120 / 93478619 : ℝ) * r12 +
      (14716120 / 93478619 : ℝ) * r13 +
      (2429896 / 93478619 : ℝ) * r14 +
      (9140925 / 14381326 : ℝ) * r15 +
      (5080405 / 186957238 : ℝ) * r16 +
      (-109112441 / 186957238 : ℝ) * r17 +
      (137865217 / 186957238 : ℝ) * r18 +
      (17146016 / 93478619 : ℝ) * r19 +
      (4859792 / 93478619 : ℝ) * r20 +
      (59323331 / 186957238 : ℝ) * r21 +
      (24894555 / 93478619 : ℝ) * r22 +
      (2429896 / 93478619 : ℝ) * r23 +
      (2650509 / 186957238 : ℝ) * r24 +
      (2429896 / 93478619 : ℝ) * r25 +
      (14716120 / 93478619 : ℝ) * r26 +
      (17146016 / 93478619 : ℝ) * r27 +
      (14716120 / 93478619 : ℝ) * r28 +
      (220613 / 186957238 : ℝ) * r29 +
      (1214948 / 93478619 : ℝ) * r30 +
      (4197953 / 186957238 : ℝ) * r31
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_93 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (93 * a / 160 - 8 * p / 15 + 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 := hL (a) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 := hL (-7 * a / 2 + 37 / 84) (a + w / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 := hL (a + w / 4) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 : P (-3 * a + 37 / 84) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 : P (-35 * a / 12 + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 : P (7 * a / 4) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 := rows.clipped (-29 * a / 12 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-29 * a / 12 + 37 / 84) = (41 * a / 12 + 2 * w - 37 / 84) by ring] at r7
  rw [max_eq_left (show (41 * a / 12 + 2 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r7
  have r8 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r9 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r10 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r12 := rows.growthTwo
  have hr13D0 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r13
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r13
  have hr14D0 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr14D1 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr14D2 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr14D3 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r14 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr14D0, hr14D1, hr14D2, hr14D3])
  rw [Fin.sum_univ_four] at r14
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r14
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r14
  have hr15D0 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D1 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D2 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr15D0, hr15D1, hr15D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r15
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r15
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r15
  have hr16D0 : (if (2 * a + w / 4) ≤ (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-29 * a / 12 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr16D1 : (if (2 * a + w / 4) ≤ (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr16D2 : (if (2 * a + w / 4) ≤ (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r16 := rows.denseThree hD ![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-29 * a / 12 + 37 / 84) + (37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-29 * a / 12 + 37 / 84) by rfl,
        show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr16D0, hr16D1, hr16D2])
  rw [Fin.sum_univ_three] at r16
  simp only [windowMass,
    show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-29 * a / 12 + 37 / 84) by rfl,
    show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-29 * a / 12 + 37 / 84), (37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r16
  rw [show (-29 * a / 12 + 37 / 84) - a = (-41 * a / 12 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r16
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 3 : ℝ) * r0 +
      (1 / 3 : ℝ) * r1 +
      (1 / 3 : ℝ) * r2 +
      (1 / 3 : ℝ) * r3 +
      (1 / 3 : ℝ) * r4 +
      (1 / 3 : ℝ) * r5 +
      (1 / 3 : ℝ) * r6 +
      (1 / 3 : ℝ) * r7 +
      (1 / 5 : ℝ) * r8 +
      (1 / 3 : ℝ) * r9 +
      (-1 / 5 : ℝ) * r10 +
      (2 / 3 : ℝ) * r11 +
      (1 / 3 : ℝ) * r12 +
      (1 / 3 : ℝ) * r13 +
      (4 / 15 : ℝ) * r14 +
      (1 / 5 : ℝ) * r15 +
      (1 / 3 : ℝ) * r16
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_94 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (120909 * a / 192050 - 8 * p / 5 - 6492 * w / 96025 + 1351129 / 21509600)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 := hL (2 * a) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 := hL (25 * a / 12) (2 * a + w / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 := rows.clipped (2 * a + w / 4) (a + 2 * w)
  rw [show (a + 2 * w) - (2 * a + w / 4) = (-a + 7 * w / 4) by ring] at r4
  rw [max_eq_left (show (-a + 7 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r4
  have r5 := rows.clipped (3 * a + w / 4) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (3 * a + w / 4) = (-a + 7 * w / 4) by ring] at r5
  rw [max_eq_left (show (-a + 7 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r5
  have r6 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r8 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r9 := rows.growthTwo
  have hr10D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr10D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr10D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (3 * a + w / 4) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (3 * a + w / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 2 = (3 * a + w / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr10D0, hr10D1, hr10D2])
  rw [Fin.sum_univ_three] at r10
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (3 * a + w / 4)] : Fin 3 → ℝ) 2 = (3 * a + w / 4) by rfl] at r10
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + w / 4) - a = (2 * a + w / 4) by ring] at r10
  have hr11D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr11D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr11D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr11D3 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr11D0, hr11D1, hr11D2, hr11D3])
  rw [Fin.sum_univ_four] at r11
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r11
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r11
  have hr12D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr12D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr12D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r12 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr12D0, hr12D1, hr12D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r12
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r12
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r12
  have hr13D0 : (if (2 * a + w / 2) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + w / 2) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + w / 2) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(2 * a + 2 * w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (2 * a + 2 * w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r13
  rw [show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4 / 5 : ℝ) * r0 +
      (4 / 5 : ℝ) * r1 +
      (109551 / 768200 : ℝ) * r2 +
      (109551 / 768200 : ℝ) * r3 +
      (109551 / 768200 : ℝ) * r4 +
      (505009 / 768200 : ℝ) * r5 +
      (1 / 5 : ℝ) * r6 +
      (-1 / 5 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (4 / 5 : ℝ) * r9 +
      (505009 / 768200 : ℝ) * r10 +
      (1 / 5 : ℝ) * r11 +
      (1 / 5 : ℝ) * r12 +
      (109551 / 768200 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_95 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (147298273 * a / 234301000 - 8 * p / 5 - 13463 * w / 1171505 + 143769383 / 2460160500)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 := hL (2 * a) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 : P (-2 * a + 37 / 84) ≤ P (6 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 : P (6 * a - 9 / 28) ≤ P (2 * a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 : P (-a + 37 / 84) ≤ P (7 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 := clipped_slope rows.monotone hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-31 * a / 12 + 37 / 84) - (2 * a)) = (-55 * a / 32 + 37 / 224) by ring] at r6
  rw [max_eq_right (show 0 ≤ (-55 * a / 32 + 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r6
  have r7 := clipped_slope rows.monotone hL (25 * a / 12) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((a + 2 * w) - (25 * a / 12)) = (-13 * a / 32 + 3 * w / 4) by ring] at r7
  rw [max_eq_left (show (-13 * a / 32 + 3 * w / 4) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r7
  have r8 := clipped_slope rows.monotone hL (-31 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((a + 2 * w) - (-31 * a / 12 + 37 / 84)) = (43 * a / 32 + 3 * w / 4 - 37 / 224) by ring] at r8
  rw [max_eq_right (show 0 ≤ (43 * a / 32 + 3 * w / 4 - 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r8
  have r9 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r10 := rows.zero (-w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r13 := rows.growthTwo
  have hr14D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr14D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr14D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r14 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr14D0, hr14D1, hr14D2])
  rw [Fin.sum_univ_three] at r14
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r14
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r14
  have hr15D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr15D0, hr15D1, hr15D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r15
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r15
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r15
  have hr16D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr16D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr16D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr16D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (7 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r16 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (7 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr16D0, hr16D1, hr16D2, hr16D3])
  rw [Fin.sum_univ_four] at r16
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] at r16
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (7 * a - 9 / 28) - a = (6 * a - 9 / 28) by ring] at r16
  have hr17D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr17D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr17D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a - w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr17D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a - w + 5 / 42) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr17D0, hr17D1, hr17D2, hr17D3])
  rw [Fin.sum_univ_four] at r17
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a - w + 5 / 42), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r17
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a - w + 5 / 42) - a = (a - w + 5 / 42) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r17
  have hr18D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr18D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr18D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (a - w + 5 / 42) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr18D0, hr18D1, hr18D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r18
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 2 = (a - w + 5 / 42) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (a - w + 5 / 42), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r18
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (a - w + 5 / 42) - a = (-w + 5 / 42) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r18
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4868 / 7625 : ℝ) * r0 +
      (3885659 / 29287625 : ℝ) * r1 +
      (1913793 / 29287625 : ℝ) * r2 +
      (3885659 / 29287625 : ℝ) * r3 +
      (1971866 / 29287625 : ℝ) * r4 +
      (3885659 / 29287625 : ℝ) * r5 +
      (1232 / 7625 : ℝ) * r6 +
      (4868 / 7625 : ℝ) * r7 +
      (1232 / 7625 : ℝ) * r8 +
      (1971866 / 29287625 : ℝ) * r9 +
      (3885659 / 29287625 : ℝ) * r10 +
      (-1971866 / 29287625 : ℝ) * r11 +
      (25401966 / 29287625 : ℝ) * r12 +
      (4 / 5 : ℝ) * r13 +
      (4 / 5 : ℝ) * r14 +
      (1971866 / 29287625 : ℝ) * r15 +
      (1971866 / 29287625 : ℝ) * r16 +
      (3885659 / 29287625 : ℝ) * r17 +
      (3885659 / 29287625 : ℝ) * r18
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_96 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-21913 * a / 4290 - 5 * p - 3643 * w / 10010 + 531961 / 800800)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 := hL (67 * a / 12 + 2 * w - 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 : P (a + 2 * w) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 := hL (-25 * a / 3 + 1) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 := rows.lip (79 * a / 12 + 2 * w - 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 := rows.lip (4 * a + w) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 := rows.lip (55 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 := clipped_slope rows.monotone hL (67 * a / 12 + 2 * w - 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-6 * a - 4 * w + 1) - (67 * a / 12 + 2 * w - 37 / 84)) = (-139 * a / 32 - 9 * w / 4 + 121 / 224) by ring] at r7
  rw [max_eq_right (show 0 ≤ (-139 * a / 32 - 9 * w / 4 + 121 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r7
  have r8 := rows.clipped (-3 * a / 2 + 37 / 84) (79 * a / 12 + 2 * w - 37 / 84)
  rw [show (79 * a / 12 + 2 * w - 37 / 84) - (-3 * a / 2 + 37 / 84) = (97 * a / 12 + 2 * w - 37 / 42) by ring] at r8
  rw [max_eq_left (show (97 * a / 12 + 2 * w - 37 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r8
  have r9 := clipped_slope rows.monotone hL (-25 * a / 3 + 1) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-5 * a / 2 + 37 / 84) - (-25 * a / 3 + 1)) = (35 * a / 16 - 47 / 224) by ring] at r9
  rw [max_eq_right (show 0 ≤ (35 * a / 16 - 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r9
  have r10 := clipped_slope rows.monotone hL (2 * a) (-25 * a / 3 + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-25 * a / 3 + 1) - (2 * a)) = (-31 * a / 8 + 3 / 8) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-31 * a / 8 + 3 / 8) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r10
  have r11 := rows.clipped (37 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (37 * a / 12) = (-13 * a / 12 + 2 * w) by ring] at r11
  rw [max_eq_left (show (-13 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r11
  have r12 := clipped_slope rows.monotone hL (-31 * a / 12 + 37 / 84) (67 * a / 12 + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((67 * a / 12 + 2 * w - 37 / 84) - (-31 * a / 12 + 37 / 84)) = (49 * a / 16 + 3 * w / 4 - 37 / 112) by ring] at r12
  rw [max_eq_right (show 0 ≤ (49 * a / 16 + 3 * w / 4 - 37 / 112) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r12
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r14 := rows.growthTwo
  have hr15D0 : (if (3 * a) ≤ (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D1 : (if (3 * a) ≤ (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (37 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D2 : (if (3 * a) ≤ (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(3 * a + w), (37 * a / 12), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (3 * a + w) + (37 * a / 12) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
        show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (37 * a / 12) by rfl,
        show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr15D0, hr15D1, hr15D2])
  rw [Fin.sum_univ_three] at r15
  simp only [windowMass,
    show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
    show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (37 * a / 12) by rfl,
    show (![(3 * a + w), (37 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r15
  rw [show (3 * a + w) - a = (2 * a + w) by ring,
    show (37 * a / 12) - a = (25 * a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r15
  have r16 := rows.pair (2 * a + w) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r16
  rw [show (2 * a + w) + (2 * a + 2 * w) - (1 + a) / 2 = (7 * a / 2 + 3 * w - 1 / 2) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (7 * a / 2 + 3 * w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])),
    add_zero] at r16
  have hr17D0 : (if (3 * a) ≤ (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-3 * a / 2 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr17D1 : (if (3 * a) ≤ (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr17D2 : (if (3 * a) ≤ (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-3 * a / 2 + 37 / 84) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-3 * a / 2 + 37 / 84) by rfl,
        show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-3 * a / 2 + 37 / 84) by rfl,
    show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(-3 * a / 2 + 37 / 84), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r17
  rw [show (-3 * a / 2 + 37 / 84) - a = (-5 * a / 2 + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (42764 / 45045 : ℝ) * r1 +
      (2281 / 45045 : ℝ) * r2 +
      (182 / 275 : ℝ) * r3 +
      (93 / 275 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (2281 / 45045 : ℝ) * r7 +
      (93 / 275 : ℝ) * r8 +
      (93 / 275 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (182 / 275 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (2 : ℝ) * r14 +
      (182 / 275 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (93 / 275 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_97 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-5 * a - 5 * p + 2251 / 3520)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 : P (-8 * a / 3 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 := hL (-8 * a / 3 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 := rows.lip (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 := hL (-31 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 : P (a + 2 * w) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 := rows.lip (25 * a / 12) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 := hL (-5 * a / 2 + 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 := hL (2 * a + w) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r8 := rows.lip (31 * a / 12) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r9 := rows.lip (55 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r10 := clipped_slope rows.monotone hL (2 * a) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-5 * a / 2 + 37 / 84) - (2 * a)) = (-27 * a / 16 + 37 / 224) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-27 * a / 16 + 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r10
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r12 := rows.growthTwo
  have hr13D0 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + 2 * w) ≤ (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(37 / 84), (2 * a + 2 * w), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (37 / 84) + (2 * a + 2 * w) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] at r13
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r13
  have r14 := rows.pair (2 * a + w) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r14
  rw [show (2 * a + w) + (2 * a + 2 * w) - (1 + a) / 2 = (7 * a / 2 + 3 * w - 1 / 2) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (7 * a / 2 + 3 * w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])),
    add_zero] at r14
  have hr15D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have hr15D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    exact ite_eq_left h
  have r15 := rows.denseThree hD ![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
    (by
      have hbudget : (-a + 37 / 84) + (2 * a + 2 * w) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr15D0, hr15D1, hr15D2])
  rw [Fin.sum_univ_three] at r15
  simp only [windowMass,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r15
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r15
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3 / 2 : ℝ) * r0 +
      (3 / 2 : ℝ) * r1 +
      (259 / 550 : ℝ) * r2 +
      (259 / 550 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (259 / 550 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (8 / 275 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (2 : ℝ) * r12 +
      (1 / 2 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_98 (rows : O2MiddleRows P a p w)
    (hlo : 12 / 125 ≤ a) (hhi : a ≤ 193 / 2000) (gates : O2MiddleGates a p w)
    (_hc0 : (a - 37 / 385) ≤ 0)
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 48 * w / 97 - 12 / 97) ≤ 0)
    (_hc3 : 0 ≤ (-7 * a / 8 - w + 47 / 336))
    (_hc4 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (_hc5 : (a + 4 * w / 7 - 37 / 294) ≤ 0)
    (_hc6 : 0 ≤ (a + 24 * w / 43 - 37 / 301))
    (_hc7 : 0 ≤ (a + 20 * w / 31 - 4 / 31))
    (_hc8 : (a + 12 * w / 17 - 79 / 595) ≤ 0)
    (_hc9 : 0 ≤ (-a / 2 - w + 1 / 10))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (166812 * a / 107 - 683653 * p / 107 - 8580 / 107)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r0 : P (-6 * a - 5 * w + 1) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r1 : P (-7 * a - 3 * w + 1) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r2 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r3 : P (23 * a / 12) ≤ P (-8 * a / 3 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r4 : P (-8 * a / 3 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r5 : P (11 * a / 4) ≤ P (-11 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r6 := hL (-6 * a - 3 * w + 1) (17 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r7 := hL (-7 * a - w + 1) (47 / 168) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r8 := hL (47 / 168) (35 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r9 := hL (35 * a / 12) (-5 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r10 := hL (-5 * a / 3 + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r11 := hL (3 * a) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r12 := hL (-19 * a / 12 + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r13 := rows.clipped (-8 * a - w + 1) (11 * a / 6)
  rw [show (11 * a / 6) - (-8 * a - w + 1) = (59 * a / 6 + w - 1) by ring] at r13
  rw [max_eq_left (show (59 * a / 6 + w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r13
  have r14 := clipped_slope rows.monotone hL (-5 * a - 5 * w + 1) (-11 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-11 * a / 6 + 37 / 84) - (-5 * a - 5 * w + 1)) = (19 * a / 16 + 15 * w / 8 - 47 / 224) by ring] at r14
  rw [max_eq_right (show 0 ≤ (19 * a / 16 + 15 * w / 8 - 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r14
  have r15 := clipped_slope rows.monotone hL (11 * a / 4) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-6 * a - 3 * w + 1) - (11 * a / 4)) = (-105 * a / 32 - 9 * w / 8 + 3 / 8) by ring] at r15
  rw [max_eq_right (show 0 ≤ (-105 * a / 32 - 9 * w / 8 + 3 / 8) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r15
  have r16 := clipped_slope rows.monotone hL (17 * a / 6) (-7 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  rw [show (3 / 8) * ((-7 * a - w + 1) - (17 * a / 6)) = (-59 * a / 16 - 3 * w / 8 + 3 / 8) by ring] at r16
  rw [max_eq_right (show 0 ≤ (-59 * a / 16 - 3 * w / 8 + 3 / 8) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r16
  have r17 := rows.clipped (-7 * a - 3 * w + 1) (7 * a / 4)
  rw [show (7 * a / 4) - (-7 * a - 3 * w + 1) = (35 * a / 4 + 3 * w - 1) by ring] at r17
  rw [max_eq_left (show (35 * a / 4 + 3 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r17
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  have r19 := rows.growthTwo
  have r20 := rows.consecutive
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r20
  have r21 := rows.pair (-7 * a - w + 1) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r21
  rw [show (-7 * a - w + 1) + (-6 * a - 3 * w + 1) - (1 + a) / 2 = (-27 * a / 2 - 4 * w + 3 / 2) by ring,
    show (-7 * a - w + 1) - a = (-8 * a - w + 1) by ring,
    show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    max_eq_left (show (-27 * a / 2 - 4 * w + 3 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])),
    add_zero] at r21
  have r22 := rows.pair (-5 * a - 5 * w + 1) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9])
  simp only [windowMass] at r22
  rw [show (-5 * a - 5 * w + 1) + (3 * a) - (1 + a) / 2 = (-5 * a / 2 - 5 * w + 1 / 2) by ring,
    show (-5 * a - 5 * w + 1) - a = (-6 * a - 5 * w + 1) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_right (show 0 ≤ (-5 * a / 2 - 5 * w + 1 / 2) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5, _hc6, _hc7, _hc8, _hc9]))] at r22
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (73920 / 107 : ℝ) * r0 +
      (113960 / 107 : ℝ) * r1 +
      (154000 / 107 : ℝ) * r2 +
      (154000 / 107 : ℝ) * r3 +
      (154000 / 107 : ℝ) * r4 +
      (73920 / 107 : ℝ) * r5 +
      (113960 / 107 : ℝ) * r6 +
      (154000 / 107 : ℝ) * r7 +
      (154000 / 107 : ℝ) * r8 +
      (154000 / 107 : ℝ) * r9 +
      (154000 / 107 : ℝ) * r10 +
      (227920 / 107 : ℝ) * r11 +
      (227920 / 107 : ℝ) * r12 +
      (113960 / 107 : ℝ) * r13 +
      (73920 / 107 : ℝ) * r14 +
      (73920 / 107 : ℝ) * r15 +
      (113960 / 107 : ℝ) * r16 +
      (73920 / 107 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (227920 / 107 : ℝ) * r19 +
      (1 : ℝ) * r20 +
      (40040 / 107 : ℝ) * r21 +
      (73920 / 107 : ℝ) * r22
  exact hbound.trans hcost

end O2MiddleCertificatesCell02

end Erdos361.Row6
