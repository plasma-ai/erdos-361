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


namespace O2MiddleCertificatesCell01

set_option maxHeartbeats 1000000 in
theorem middle_leaf_1 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (564 * a / 547 - 225 * p / 547 + 186 * w / 547 - 109 / 15316)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 : P (-3 * a + 37 / 84) ≤ P (-3 * a - 2 * w + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 : P (-3 * a - 2 * w + 47 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 : P (a + 2 * w) ≤ P (-7 * a - 2 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r4 : P (43 * a / 12) ≤ P (-a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r6 := rows.lip (55 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r7 := rows.clipped (a + w) (-8 * a - 2 * w + 1)
  rw [show (-8 * a - 2 * w + 1) - (a + w) = (-9 * a - 3 * w + 1) by ring] at r7
  rw [max_eq_left (show (-9 * a - 3 * w + 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r7
  have r8 := rows.clipped (13 * a / 6) (a + 2 * w)
  rw [show (a + 2 * w) - (13 * a / 6) = (-7 * a / 6 + 2 * w) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-7 * a / 6 + 2 * w) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r8
  have r9 := rows.clipped (-7 * a - 3 * w + 1) (a + w)
  rw [show (a + w) - (-7 * a - 3 * w + 1) = (8 * a + 4 * w - 1) by ring] at r9
  rw [max_eq_left (show (8 * a + 4 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r9
  have r10 := rows.clipped (2 * a) (-7 * a - 3 * w + 1)
  rw [show (-7 * a - 3 * w + 1) - (2 * a) = (-9 * a - 3 * w + 1) by ring] at r10
  rw [max_eq_left (show (-9 * a - 3 * w + 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r10
  have r11 := rows.zero (a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r12 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r13 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r14 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r15 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r16 := rows.growthTwo
  have hr17D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (13 * a / 6) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(37 / 84), (37 / 84), (13 * a / 6)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (13 * a / 6) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 = (13 * a / 6) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 = (13 * a / 6) by rfl] at r17
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (13 * a / 6) - a = (7 * a / 6) by ring] at r17
  have hr18D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr18D3 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr18D0, hr18D1, hr18D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r18
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r18
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r18
  have hr19D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr19D0, hr19D1, hr19D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r19
  have hr20D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr20D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r20
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r20
  have hr21D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr21D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr21D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr21D1, hr21D2, hr21D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r21
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r21
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r21
  have r22 := rows.pair (7 * a / 6) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r22
  rw [show (7 * a / 6) + (55 * a / 12) - (1 + a) / 2 = (21 * a / 4 - 1 / 2) by ring,
    show (7 * a / 6) - a = (a / 6) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring,
    max_eq_right (show 0 ≤ (21 * a / 4 - 1 / 2) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r22
  have hr23D0 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr23D1 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr23D2 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r23 := rows.denseThree hD ![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-7 * a - 2 * w + 1) + (4 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr23D0, hr23D1, hr23D2])
  rw [Fin.sum_univ_three] at r23
  simp only [windowMass,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r23
  rw [show (-7 * a - 2 * w + 1) - a = (-8 * a - 2 * w + 1) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r23
  have hr24D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr24D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr24D0, hr24D1, hr24D2])
  rw [Fin.sum_univ_three] at r24
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r24
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (461 / 2735 : ℝ) * r0 +
      (461 / 2735 : ℝ) * r1 +
      (461 / 2735 : ℝ) * r2 +
      (2 / 547 : ℝ) * r3 +
      (95 / 547 : ℝ) * r4 +
      (4 / 547 : ℝ) * r5 +
      (95 / 547 : ℝ) * r6 +
      (2 / 547 : ℝ) * r7 +
      (95 / 547 : ℝ) * r8 +
      (24 / 2735 : ℝ) * r9 +
      (24 / 2735 : ℝ) * r10 +
      (95 / 547 : ℝ) * r11 +
      (384 / 547 : ℝ) * r12 +
      (2 / 547 : ℝ) * r13 +
      (-1914 / 2735 : ℝ) * r14 +
      (2244 / 2735 : ℝ) * r15 +
      (97 / 547 : ℝ) * r16 +
      (95 / 547 : ℝ) * r17 +
      (4 / 547 : ℝ) * r18 +
      (219 / 547 : ℝ) * r19 +
      (161 / 547 : ℝ) * r20 +
      (2 / 547 : ℝ) * r21 +
      (95 / 547 : ℝ) * r22 +
      (2 / 547 : ℝ) * r23 +
      (97 / 547 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_2 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 : P (-3 * a + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 := rows.zero (2 * a / 3) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r4 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := rows.repeated 1 (5 * a / 3) (37 / 84) (2 * a / 3) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by norm_num; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by norm_num) (by rw [show (5 * a / 3) - a = (2 * a / 3) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (5 * a / 3) (37 / 84) (2 * a / 3) = (a / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r5
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r5
  rw [show (5 * a / 3) - a = (2 * a / 3) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])),
    zero_div,
    add_zero] at r5
  have hr6D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr6D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr6D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r6 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr6D0, hr6D1, hr6D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r6
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r6
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r6
  have hr7D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr7D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr7D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r7 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr7D0, hr7D1, hr7D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r7
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r7
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r7
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3 / 8 : ℝ) * r0 +
      (3 / 4 : ℝ) * r1 +
      (3 / 8 : ℝ) * r2 +
      (-3 / 4 : ℝ) * r3 +
      (5 / 8 : ℝ) * r4 +
      (3 / 8 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 4 : ℝ) * r7
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_3 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-473 * a / 610 - 8 * p / 5 + 221 * w / 1220 + 2701 / 14640)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 := clipped_slope rows.monotone hL (-31 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  rw [show (3 / 8) * ((a + 2 * w) - (-31 * a / 12 + 37 / 84)) = (43 * a / 32 + 3 * w / 4 - 37 / 224) by ring] at r3
  rw [max_eq_right (show 0 ≤ (43 * a / 32 + 3 * w / 4 - 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r3
  have r4 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r6 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r7 := rows.growthTwo
  have hr8D0 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr8D1 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr8D2 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r8 := rows.denseThree hD ![(2 * a + 2 * w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (2 * a + 2 * w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr8D0, hr8D1, hr8D2])
  rw [Fin.sum_univ_three] at r8
  simp only [windowMass,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r8
  rw [show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r8
  have hr9D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr9D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr9D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r9 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr9D0, hr9D1, hr9D2])
  rw [Fin.sum_univ_three] at r9
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r9
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r9
  have hr10D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr10D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr10D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr10D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr10D0, hr10D1, hr10D2, hr10D3])
  rw [Fin.sum_univ_four] at r10
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r10
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r10
  have hr11D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr11D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr11D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr11D0, hr11D1, hr11D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r11
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r11
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r11
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4 / 5 : ℝ) * r0 +
      (511 / 1220 : ℝ) * r1 +
      (511 / 1220 : ℝ) * r2 +
      (4 / 5 : ℝ) * r3 +
      (1 / 5 : ℝ) * r4 +
      (-1 / 5 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (4 / 5 : ℝ) * r7 +
      (511 / 1220 : ℝ) * r8 +
      (93 / 244 : ℝ) * r9 +
      (1 / 5 : ℝ) * r10 +
      (1 / 5 : ℝ) * r11
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_4 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (553 * a / 755 - 2 * p + 1761 * w / 3020 + 141 / 6040)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 : P (-31 * a / 12 + 37 / 84) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 := rows.lip (-31 * a / 12 + 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 := hL (-6 * a - 4 * w + 1) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 := hL (25 * a / 12) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r4 := hL (-5 * a / 2 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := hL (13 * a / 6) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r6 := hL (-29 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r7 := clipped_slope rows.monotone hL (2 * a) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  rw [show (3 / 8) * ((-6 * a - 4 * w + 1) - (2 * a)) = (-3 * a - 3 * w / 2 + 3 / 8) by ring] at r7
  rw [max_eq_right (show 0 ≤ (-3 * a - 3 * w / 2 + 3 / 8) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r7
  have r8 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r9 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r9
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])),
    add_zero] at r9
  have r10 := rows.growthTwo
  have hr11D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr11D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr11D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr11D0, hr11D1, hr11D2])
  rw [Fin.sum_univ_three] at r11
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r11
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r11
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (63 / 1510 : ℝ) * r0 +
      (63 / 1510 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (1 : ℝ) * r11
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_5 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-2 * p + 2 * w / 5 + 3769 / 36240)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 := rows.lip (-31 * a / 12 + 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 := hL (-6 * a - 4 * w + 1) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r4 := hL (25 * a / 12) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := hL (-5 * a / 2 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r6 := hL (13 * a / 6) (-29 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r7 := hL (-29 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r8 := clipped_slope rows.monotone hL (2 * a) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  rw [show (3 / 8) * ((-6 * a - 4 * w + 1) - (2 * a)) = (-3 * a - 3 * w / 2 + 3 / 8) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-3 * a - 3 * w / 2 + 3 / 8) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]))] at r8
  have r9 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r10 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r11 := rows.growthTwo
  have hr12D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr12D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have hr12D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    exact ite_eq_left h
  have r12 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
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
  have r13 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r13
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])),
    add_zero] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1106 / 2265 : ℝ) * r0 +
      (252 / 3775 : ℝ) * r1 +
      (252 / 3775 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (3523 / 3775 : ℝ) * r8 +
      (1106 / 2265 : ℝ) * r9 +
      (1159 / 2265 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 / 2 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_6 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : 0 ≤ (a + 24 * w / 41 - 37 / 287))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (147 * a / 755 - 8 * p + 4979 * w / 3020 + 10669 / 126840)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r0 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r1 := hL (-31 * a / 12 + 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r2 := hL (3 * a) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r3 := rows.lip (-19 * a / 12 + 37 / 84) (-5 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r4 := hL (-19 * a / 12 + 37 / 84) (-5 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r5 := hL (-5 * a - 4 * w + 1) (37 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r6 := hL (37 * a / 12) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r7 := hL (-3 * a / 2 + 37 / 84) (19 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r8 := hL (19 * a / 6) (-17 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r9 := hL (-17 * a / 12 + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r10 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  have r11 := rows.growthTwo
  have r12 := rows.pure (37 / 84) (3 * a) (3 * a)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r12
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring] at r12
  have r13 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r13
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r13
  have r14 := rows.pair (-5 * a - 4 * w + 1) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])
  simp only [windowMass] at r14
  rw [show (-5 * a - 4 * w + 1) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-15 * a / 2 - 4 * w + 79 / 84) by ring,
    show (-5 * a - 4 * w + 1) - a = (-6 * a - 4 * w + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-15 * a / 2 - 4 * w + 79 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2])),
    add_zero] at r14
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (2 : ℝ) * r2 +
      (908 / 3775 : ℝ) * r3 +
      (6642 / 3775 : ℝ) * r4 +
      (3 : ℝ) * r5 +
      (3 : ℝ) * r6 +
      (3 : ℝ) * r7 +
      (3 : ℝ) * r8 +
      (3 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (3 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 / 3 : ℝ) * r13 +
      (1 : ℝ) * r14
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_7 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (564 * a / 547 - 225 * p / 547 + 186 * w / 547 - 109 / 15316)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 : P (-3 * a + 37 / 84) ≤ P (-3 * a - 2 * w + 47 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 : P (-3 * a - 2 * w + 47 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 : P (a + 2 * w) ≤ P (-7 * a - 2 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r4 : P (43 * a / 12) ≤ P (-a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.lip (55 * a / 12) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.clipped (a + w) (-8 * a - 2 * w + 1)
  rw [show (-8 * a - 2 * w + 1) - (a + w) = (-9 * a - 3 * w + 1) by ring] at r7
  rw [max_eq_left (show (-9 * a - 3 * w + 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r7
  have r8 := rows.clipped (13 * a / 6) (a + 2 * w)
  rw [show (a + 2 * w) - (13 * a / 6) = (-7 * a / 6 + 2 * w) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-7 * a / 6 + 2 * w) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r8
  have r9 := rows.clipped (-7 * a - 3 * w + 1) (a + w)
  rw [show (a + w) - (-7 * a - 3 * w + 1) = (8 * a + 4 * w - 1) by ring] at r9
  rw [max_eq_left (show (8 * a + 4 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r9
  have r10 := rows.clipped (2 * a) (-7 * a - 3 * w + 1)
  rw [show (-7 * a - 3 * w + 1) - (2 * a) = (-9 * a - 3 * w + 1) by ring] at r10
  rw [max_eq_left (show (-9 * a - 3 * w + 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r10
  have r11 := rows.zero (a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.growthTwo
  have hr17D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (13 * a / 6) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(37 / 84), (37 / 84), (13 * a / 6)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (13 * a / 6) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 = (13 * a / 6) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (13 * a / 6)] : Fin 3 → ℝ) 2 = (13 * a / 6) by rfl] at r17
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (13 * a / 6) - a = (7 * a / 6) by ring] at r17
  have hr18D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr18D3 : (if (2 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr18D0, hr18D1, hr18D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r18
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (a + w) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r18
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r18
  have hr19D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr19D0, hr19D1, hr19D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r19
  have hr20D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr20D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r20
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r20
  have hr21D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr21D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr21D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr21D1, hr21D2, hr21D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r21
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r21
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r21
  have r22 := rows.pair (7 * a / 6) (55 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r22
  rw [show (7 * a / 6) + (55 * a / 12) - (1 + a) / 2 = (21 * a / 4 - 1 / 2) by ring,
    show (7 * a / 6) - a = (a / 6) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring,
    max_eq_right (show 0 ≤ (21 * a / 4 - 1 / 2) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r22
  have hr23D0 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr23D1 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr23D2 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r23 := rows.denseThree hD ![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a - 2 * w + 1) + (4 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr23D0, hr23D1, hr23D2])
  rw [Fin.sum_univ_three] at r23
  simp only [windowMass,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(-7 * a - 2 * w + 1), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r23
  rw [show (-7 * a - 2 * w + 1) - a = (-8 * a - 2 * w + 1) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r23
  have hr24D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr24D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr24D0, hr24D1, hr24D2])
  rw [Fin.sum_univ_three] at r24
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r24
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (461 / 2735 : ℝ) * r0 +
      (461 / 2735 : ℝ) * r1 +
      (461 / 2735 : ℝ) * r2 +
      (2 / 547 : ℝ) * r3 +
      (95 / 547 : ℝ) * r4 +
      (4 / 547 : ℝ) * r5 +
      (95 / 547 : ℝ) * r6 +
      (2 / 547 : ℝ) * r7 +
      (95 / 547 : ℝ) * r8 +
      (24 / 2735 : ℝ) * r9 +
      (24 / 2735 : ℝ) * r10 +
      (95 / 547 : ℝ) * r11 +
      (384 / 547 : ℝ) * r12 +
      (2 / 547 : ℝ) * r13 +
      (-1914 / 2735 : ℝ) * r14 +
      (2244 / 2735 : ℝ) * r15 +
      (97 / 547 : ℝ) * r16 +
      (95 / 547 : ℝ) * r17 +
      (4 / 547 : ℝ) * r18 +
      (219 / 547 : ℝ) * r19 +
      (161 / 547 : ℝ) * r20 +
      (2 / 547 : ℝ) * r21 +
      (95 / 547 : ℝ) * r22 +
      (2 / 547 : ℝ) * r23 +
      (97 / 547 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_8 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (9 * a / 8 - p / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 : P (-3 * a + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.zero (2 * a / 3) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.repeated 1 (5 * a / 3) (37 / 84) (2 * a / 3) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by norm_num; linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by norm_num) (by rw [show (5 * a / 3) - a = (2 * a / 3) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (5 * a / 3) (37 / 84) (2 * a / 3) = (a / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r5
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r5
  rw [show (5 * a / 3) - a = (2 * a / 3) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])),
    zero_div,
    add_zero] at r5
  have hr6D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr6D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr6D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r6 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr6D0, hr6D1, hr6D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r6
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r6
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r6
  have hr7D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr7D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr7D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r7 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr7D0, hr7D1, hr7D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r7
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r7
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r7
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3 / 8 : ℝ) * r0 +
      (3 / 4 : ℝ) * r1 +
      (3 / 8 : ℝ) * r2 +
      (-3 / 4 : ℝ) * r3 +
      (5 / 8 : ℝ) * r4 +
      (3 / 8 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 4 : ℝ) * r7
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_9 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-473 * a / 610 - 8 * p / 5 + 221 * w / 1220 + 2701 / 14640)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 := clipped_slope rows.monotone hL (-31 * a / 12 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((a + 2 * w) - (-31 * a / 12 + 37 / 84)) = (43 * a / 32 + 3 * w / 4 - 37 / 224) by ring] at r3
  rw [max_eq_right (show 0 ≤ (43 * a / 32 + 3 * w / 4 - 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r3
  have r4 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.growthTwo
  have hr8D0 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr8D1 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr8D2 : (if (6 / 25) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r8 := rows.denseThree hD ![(2 * a + 2 * w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (2 * a + 2 * w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr8D0, hr8D1, hr8D2])
  rw [Fin.sum_univ_three] at r8
  simp only [windowMass,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + 2 * w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r8
  rw [show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r8
  have hr9D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr9D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr9D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r9 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr9D0, hr9D1, hr9D2])
  rw [Fin.sum_univ_three] at r9
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r9
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r9
  have hr10D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr10D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr10D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr10D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr10D0, hr10D1, hr10D2, hr10D3])
  rw [Fin.sum_univ_four] at r10
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r10
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r10
  have hr11D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr11D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr11D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr11D0, hr11D1, hr11D2]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r11
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r11
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r11
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4 / 5 : ℝ) * r0 +
      (511 / 1220 : ℝ) * r1 +
      (511 / 1220 : ℝ) * r2 +
      (4 / 5 : ℝ) * r3 +
      (1 / 5 : ℝ) * r4 +
      (-1 / 5 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (4 / 5 : ℝ) * r7 +
      (511 / 1220 : ℝ) * r8 +
      (93 / 244 : ℝ) * r9 +
      (1 / 5 : ℝ) * r10 +
      (1 / 5 : ℝ) * r11
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_10 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (7 * a / 8 - 2 * p + 3 * w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 := hL (-31 * a / 12 + 37 / 84) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 := hL (-5 * a / 2 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 := hL (13 * a / 6) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r4 := clipped_slope rows.monotone hL (-6 * a - 4 * w + 1) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-5 * a / 2 + 37 / 84) - (-6 * a - 4 * w + 1)) = (21 * a / 16 + 3 * w / 2 - 47 / 224) by ring] at r4
  rw [max_eq_right (show 0 ≤ (21 * a / 16 + 3 * w / 2 - 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r4
  have r5 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r6
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r6
  have r7 := rows.growthTwo
  have hr8D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr8D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr8D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r8 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_11 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (25 * a / 32 - 5 * p + 3 * w / 2)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 : P (-37 * a / 12 + 37 / 84) ≤ P (19 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 : P (19 * a / 12) ≤ P (a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 := hL (2 * a) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 := hL (25 * a / 12) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r4 := hL (-5 * a / 2 + 37 / 84) (13 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r5 := hL (13 * a / 6) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r6 := hL (-25 * a / 12 + 37 / 84) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r7 := hL (31 * a / 12) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r8 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r9 := clipped_slope rows.monotone hL (-31 * a / 12 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((25 * a / 12) - (-31 * a / 12 + 37 / 84)) = (7 * a / 4 - 37 / 224) by ring] at r9
  rw [max_eq_right (show 0 ≤ (7 * a / 4 - 37 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r9
  have r10 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.pair (-25 * a / 12 + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r11
  rw [show (-25 * a / 12 + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-7 * a / 12 + 2 * w - 5 / 84) by ring,
    show (-25 * a / 12 + 37 / 84) - a = (-37 * a / 12 + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-7 * a / 12 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r11
  have r12 := rows.growthTwo
  have hr13D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (2 : ℝ) * r2 +
      (2 : ℝ) * r3 +
      (2 : ℝ) * r4 +
      (2 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (2 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (2 : ℝ) * r12 +
      (1 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_12 (rows : O2MiddleRows P a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 12 / 125) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-41 * a / 48 - w + 47 / 336))
    (_hc1 : 0 ≤ (a + 2 * w / 3 - 19 / 150))
    (_hc2 : (a + 24 * w / 41 - 37 / 287) ≤ 0)
    (_hc3 : 0 ≤ (a + 48 * w / 97 - 12 / 97))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (17 * a / 24 - 8 * p + 9 * w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r0 := hL (3 * a) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r1 := hL (-19 * a / 12 + 37 / 84) (-5 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r2 := hL (-3 * a / 2 + 37 / 84) (19 * a / 6) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r3 := hL (19 * a / 6) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r4 := clipped_slope rows.monotone hL (-5 * a - 4 * w + 1) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-3 * a / 2 + 37 / 84) - (-5 * a - 4 * w + 1)) = (21 * a / 16 + 3 * w / 2 - 47 / 224) by ring] at r4
  rw [max_eq_right (show 0 ≤ (21 * a / 16 + 3 * w / 2 - 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]))] at r4
  have r5 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r6
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r6
  have r7 := rows.growthTwo
  have r8 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r8
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r8
  have r9 := rows.pure (37 / 84) (3 * a) (3 * a)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r9
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring] at r9
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3 : ℝ) * r0 +
      (3 : ℝ) * r1 +
      (3 : ℝ) * r2 +
      (3 : ℝ) * r3 +
      (3 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (3 : ℝ) * r7 +
      (1 / 3 : ℝ) * r8 +
      (1 : ℝ) * r9
  exact hbound.trans hcost

end O2MiddleCertificatesCell01

end Erdos361.Row6
