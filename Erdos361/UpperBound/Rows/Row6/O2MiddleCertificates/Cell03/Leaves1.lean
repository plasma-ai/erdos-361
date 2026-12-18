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


namespace O2MiddleCertificatesCell03

theorem middle_leaf_1 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_2 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_3 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_4 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_5 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

theorem middle_leaf_6 (_rows : O2MiddleRows P a p w)
    (_hlo : 193 / 2000 ≤ a) (_hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : 0 ≤ (a + 6 * w / 7 - 1 / 7))
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  exfalso; linarith only [_hlo, _hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]

set_option maxHeartbeats 1000000 in
theorem middle_leaf_7 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4779965 * a / 4980168 - 41435 * p / 276676 - 31969 * w / 830028 + 168979 / 9960336)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 : P (5 * a / 3) ≤ P (a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 : P (a - w + 5 / 42) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r4 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r5 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r6 : P (31 * a / 12) ≤ P (-23 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r7 : P (-23 * a / 12 + 37 / 84) ≤ P (8 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r8 := rows.lip (3 * a + w) (-a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r9 : P (-a + 37 / 84) ≤ P (43 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r10 := rows.clipped (25 * a / 12) (a + 2 * w)
  rw [show (a + 2 * w) - (25 * a / 12) = (-13 * a / 12 + 2 * w) by ring] at r10
  rw [max_eq_left (show (-13 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r10
  have r11 := rows.zero (a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r12 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r13 := rows.zero (7 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r15 := rows.growthTwo
  have r16 := rows.pair (37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r16
  rw [show (37 / 84) + (13 * a / 12) - (1 + a) / 2 = (7 * a / 12 - 5 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (13 * a / 12) - a = (a / 12) by ring,
    max_eq_left (show (7 * a / 12 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])),
    add_zero] at r16
  have hr17D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r17
  have hr18D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr18D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (25 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(37 / 84), (37 / 84), (25 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (25 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] at r18
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (25 * a / 12) - a = (13 * a / 12) by ring] at r18
  have hr19D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (8 * a / 3) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (8 * a / 3) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr19D0, hr19D1, hr19D2, hr19D3])
  rw [Fin.sum_univ_four] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (8 * a / 3) - a = (5 * a / 3) by ring] at r19
  have hr20D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr20D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr20D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D2, hr20D3])
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r20
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r21
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r21
  have hr22D0 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D1 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D2 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D3 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (31 * a / 12) + (31 * a / 12) + (31 * a / 12) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r22
  rw [show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r22
  have hr23D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r23 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (43 * a / 12) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr23D1, hr23D2, hr23D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r23
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] at r23
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r23
  have hr24D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (19 * a / 12) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (19 * a / 12) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr24D0, hr24D2, hr24D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (19 * a / 12) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r24
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (19 * a / 12) - a = (7 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 4 : ℝ) * r0 +
      (1 / 4 : ℝ) * r1 +
      (1 / 4 : ℝ) * r2 +
      (1 / 4 : ℝ) * r3 +
      (1 / 4 : ℝ) * r4 +
      (31969 / 830028 : ℝ) * r5 +
      (1 / 4 : ℝ) * r6 +
      (1 / 4 : ℝ) * r7 +
      (31969 / 830028 : ℝ) * r8 +
      (18434 / 69169 : ℝ) * r9 +
      (1 / 4 : ℝ) * r10 +
      (1 / 4 : ℝ) * r11 +
      (9217 / 69169 : ℝ) * r12 +
      (4567 / 276676 : ℝ) * r13 +
      (41518 / 69169 : ℝ) * r14 +
      (1 / 4 : ℝ) * r15 +
      (1 / 4 : ℝ) * r16 +
      (1 / 4 : ℝ) * r17 +
      (1 / 4 : ℝ) * r18 +
      (1 / 4 : ℝ) * r19 +
      (23167 / 830028 : ℝ) * r20 +
      (69335 / 1245042 : ℝ) * r21 +
      (4567 / 830028 : ℝ) * r22 +
      (9217 / 69169 : ℝ) * r23 +
      (4567 / 276676 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_8 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-2566 * a / 2277 - 186 * p / 253 + 1184 / 5313)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 := hL (a) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 := hL (-7 * a / 2 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 := hL (13 * a / 12) (a + w / 4) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 : P (-7 * a - 3 * w + 1) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r4 : P (-8 * a - w + 1) ≤ P (-8 * a / 3 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r5 : P (-8 * a / 3 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r6 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r7 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r8 := rows.lip (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r9 : P (a + 2 * w) ≤ P (2 * a + w / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r10 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r11 : P (-2 * a + 37 / 84) ≤ P (31 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r12 : P (31 * a / 12) ≤ P (8 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r13 : P (3 * a + w) ≤ P (-a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r14 : P (-a + 37 / 84) ≤ P (43 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r15 : P (43 * a / 12) ≤ P (-11 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r16 : P (-11 * a / 12 + 37 / 84) ≤ P (11 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r17 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r18 := rows.clipped (-7 * a - 3 * w + 1) (5 * a / 3)
  rw [show (5 * a / 3) - (-7 * a - 3 * w + 1) = (26 * a / 3 + 3 * w - 1) by ring] at r18
  rw [max_eq_left (show (26 * a / 3 + 3 * w - 1) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r18
  have r19 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r20 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r21 := rows.growthTwo
  have hr22D0 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D1 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr22D2 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr22D0, hr22D1, hr22D2])
  rw [Fin.sum_univ_three] at r22
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r22
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r22
  have hr23D0 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D1 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (11 * a / 3) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr23D2 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (11 * a / 3) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r23 := rows.denseThree hD ![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (11 * a / 3) + (11 * a / 3) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 1 = (11 * a / 3) by rfl,
        show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 2 = (11 * a / 3) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr23D0, hr23D1, hr23D2])
  rw [Fin.sum_univ_three] at r23
  simp only [windowMass,
    show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 1 = (11 * a / 3) by rfl,
    show (![(-a + 37 / 84), (11 * a / 3), (11 * a / 3)] : Fin 3 → ℝ) 2 = (11 * a / 3) by rfl] at r23
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (11 * a / 3) - a = (8 * a / 3) by ring] at r23
  have hr24D0 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D1 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr24D3 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (8 * a / 3) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (8 * a / 3) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr24D0, hr24D1, hr24D2, hr24D3])
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] at r24
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (8 * a / 3) - a = (5 * a / 3) by ring] at r24
  have hr25D0 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr25D1 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr25D2 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr25D3 : (if (2 * a + w / 4) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r25 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr25D0, hr25D1, hr25D2, hr25D3])
  rw [Fin.sum_univ_four] at r25
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r25
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r25
  have hr26D0 : (if (2 * a + w / 4) ≤ (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (2 * a + w / 4) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr26D1 : (if (2 * a + w / 4) ≤ (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr26D2 : (if (2 * a + w / 4) ≤ (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r26 := rows.denseThree hD ![(2 * a + w / 4), (4 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (2 * a + w / 4) + (4 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w / 4) by rfl,
        show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr26D0, hr26D1, hr26D2])
  rw [Fin.sum_univ_three] at r26
  simp only [windowMass,
    show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w / 4) by rfl,
    show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(2 * a + w / 4), (4 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r26
  rw [show (2 * a + w / 4) - a = (a + w / 4) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (64 / 253 : ℝ) * r0 +
      (64 / 253 : ℝ) * r1 +
      (64 / 253 : ℝ) * r2 +
      (64 / 253 : ℝ) * r3 +
      (64 / 253 : ℝ) * r4 +
      (64 / 253 : ℝ) * r5 +
      (64 / 253 : ℝ) * r6 +
      (64 / 253 : ℝ) * r7 +
      (61 / 253 : ℝ) * r8 +
      (64 / 253 : ℝ) * r9 +
      (61 / 759 : ℝ) * r10 +
      (314 / 2277 : ℝ) * r11 +
      (314 / 2277 : ℝ) * r12 +
      (323 / 759 : ℝ) * r13 +
      (262 / 2277 : ℝ) * r14 +
      (262 / 2277 : ℝ) * r15 +
      (262 / 2277 : ℝ) * r16 +
      (128 / 253 : ℝ) * r17 +
      (64 / 253 : ℝ) * r18 +
      (64 / 253 : ℝ) * r19 +
      (189 / 253 : ℝ) * r20 +
      (125 / 253 : ℝ) * r21 +
      (125 / 253 : ℝ) * r22 +
      (131 / 2277 : ℝ) * r23 +
      (64 / 253 : ℝ) * r24 +
      (61 / 759 : ℝ) * r25 +
      (64 / 253 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_9 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-63464639 * a / 27183258 - 204695 * p / 27129 - 1000821 * w / 6040724 + 2521164883 / 6089049792)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 : P (5 * a / 3) ≤ P (-7 * a - 3 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 : P (-7 * a - 3 * w + 1) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r4 := hL (2 * a) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r5 := hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r6 := hL (-5 * a / 2 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r7 := rows.lip (25 * a / 12) (2 * a - 2 * w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r8 : P (-2 * a + 37 / 84) ≤ P (31 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r9 := rows.lip (3 * a) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r10 := clipped_slope rows.monotone hL (-5 * a / 2 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  rw [show (3 / 8) * ((a + 2 * w) - (-5 * a / 2 + 37 / 84)) = (21 * a / 16 + 3 * w / 4 - 37 / 224) by ring] at r10
  rw [max_eq_left (show (21 * a / 16 + 3 * w / 4 - 37 / 224) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r10
  have r11 := clipped_slope rows.monotone hL (-11 * a / 4 + 37 / 84) (-8 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  rw [show (3 / 8) * ((-8 * a - w + 1) - (-11 * a / 4 + 37 / 84)) = (-63 * a / 32 - 3 * w / 8 + 47 / 224) by ring] at r11
  rw [max_eq_right (show 0 ≤ (-63 * a / 32 - 3 * w / 8 + 47 / 224) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r11
  have r12 := rows.clipped (3 * a - 2 * w + 5 / 42) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (3 * a - 2 * w + 5 / 42) = (-a + 4 * w - 5 / 42) by ring] at r12
  rw [max_eq_left (show (-a + 4 * w - 5 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r12
  have r13 := rows.zero (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r15 := rows.growthTwo
  have hr16D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr16D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr16D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r16 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr16D0, hr16D1, hr16D2])
  rw [Fin.sum_univ_three] at r16
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r16
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r16
  have hr17D1 : (if (2 * a + w / 2) ≤ (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a + w / 2) ≤ (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr17D3 : (if (2 * a + w / 2) ≤ (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-11 * a / 4 + 37 / 84) + (2 * a + 2 * w) + (2 * a + 2 * w) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-11 * a / 4 + 37 / 84) by rfl,
        show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr17D1, hr17D2, hr17D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r17
  simp only [windowMass,
    show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-11 * a / 4 + 37 / 84) by rfl,
    show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-11 * a / 4 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] at r17
  rw [show (-11 * a / 4 + 37 / 84) - a = (-15 * a / 4 + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r17
  have r18 := rows.pair (31 * a / 12) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r18
  rw [show (31 * a / 12) + (3 * a) - (1 + a) / 2 = (61 * a / 12 - 1 / 2) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (61 * a / 12 - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])),
    add_zero] at r18
  have hr19D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr19D3 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (3 * a - 2 * w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a + 2 * w) + (3 * a - 2 * w + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 = (3 * a - 2 * w + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr19D0, hr19D1, hr19D2, hr19D3])
  rw [Fin.sum_univ_four] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 = (3 * a - 2 * w + 5 / 42) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a - 2 * w + 5 / 42) - a = (2 * a - 2 * w + 5 / 42) by ring] at r19
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (6905 / 27129 : ℝ) * r0 +
      (6905 / 27129 : ℝ) * r1 +
      (6905 / 27129 : ℝ) * r2 +
      (6905 / 27129 : ℝ) * r3 +
      (20726851 / 9061086 : ℝ) * r4 +
      (669287 / 3020362 : ℝ) * r5 +
      (10112 / 27129 : ℝ) * r6 +
      (10112 / 27129 : ℝ) * r7 +
      (6905 / 27129 : ℝ) * r8 +
      (6905 / 27129 : ℝ) * r9 +
      (17349443 / 9061086 : ℝ) * r10 +
      (6905 / 27129 : ℝ) * r11 +
      (10112 / 27129 : ℝ) * r12 +
      (6905 / 27129 : ℝ) * r13 +
      (20224 / 27129 : ℝ) * r14 +
      (24991 / 9043 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (6905 / 27129 : ℝ) * r17 +
      (6905 / 27129 : ℝ) * r18 +
      (10112 / 27129 : ℝ) * r19
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_10 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-1401 * a / 2672 - 5 * p - 57 * w / 668 + 7717 / 37408)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 := hL (2 * a) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 := hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 := hL (9 * a + 4 * w - 37 / 42) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 := hL (-5 * a / 2 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r4 := hL (25 * a / 12) (2 * a - 2 * w + 5 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r5 := clipped_slope rows.monotone hL (9 * a + 4 * w - 37 / 42) (25 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  rw [show (3 / 8) * ((25 * a / 12) - (9 * a + 4 * w - 37 / 42)) = (-83 * a / 32 - 3 * w / 2 + 37 / 112) by ring] at r5
  rw [max_eq_right (show 0 ≤ (-83 * a / 32 - 3 * w / 2 + 37 / 112) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r5
  have r6 := rows.clipped (3 * a - 2 * w + 5 / 42) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (3 * a - 2 * w + 5 / 42) = (-a + 4 * w - 5 / 42) by ring] at r6
  rw [max_eq_left (show (-a + 4 * w - 5 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r6
  have r7 := clipped_slope rows.monotone hL (2 * a) (9 * a + 4 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  rw [show (3 / 8) * ((9 * a + 4 * w - 37 / 42) - (2 * a)) = (21 * a / 8 + 3 * w / 2 - 37 / 112) by ring] at r7
  rw [max_eq_left (show (21 * a / 8 + 3 * w / 2 - 37 / 112) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r7
  have r8 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r9 := rows.growthTwo
  have hr10D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr10D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr10D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr10D0, hr10D1, hr10D2])
  rw [Fin.sum_univ_three] at r10
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r10
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r10
  have hr11D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr11D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr11D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr11D3 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a - 2 * w + 5 / 42) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r11 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (2 * a + 2 * w) + (3 * a - 2 * w + 5 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 = (3 * a - 2 * w + 5 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr11D0, hr11D1, hr11D2, hr11D3])
  rw [Fin.sum_univ_four] at r11
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (2 * a + 2 * w), (3 * a - 2 * w + 5 / 42)] : Fin 4 → ℝ) 3 = (3 * a - 2 * w + 5 / 42) by rfl] at r11
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a - 2 * w + 5 / 42) - a = (2 * a - 2 * w + 5 / 42) by ring] at r11
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1603 / 4446 : ℝ) * r0 +
      (803785 / 742482 : ℝ) * r1 +
      (154969 / 371241 : ℝ) * r2 +
      (1603 / 4446 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (310 / 2223 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (93 / 167 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (2 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_11 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-1339 * a / 256 - 625 * p / 64 + 29 * w / 128 + 235 / 336)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 := hL (2 * a) (a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 := rows.lip (3 * a) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 := rows.clipped (-8 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1)
  rw [show (-6 * a - 5 * w + 1) - (-8 * a / 3 + 37 / 84) = (-10 * a / 3 - 5 * w + 47 / 84) by ring] at r3
  rw [max_eq_left (show (-10 * a / 3 - 5 * w + 47 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r3
  have r4 := rows.clipped (-3 * a / 2 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-3 * a / 2 + 37 / 84) = (7 * a / 2 + 2 * w - 37 / 84) by ring] at r4
  rw [max_eq_left (show (7 * a / 2 + 2 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r4
  have r5 := rows.clipped (-5 * a - 5 * w + 1) (-2 * a + 37 / 84)
  rw [show (-2 * a + 37 / 84) - (-5 * a - 5 * w + 1) = (3 * a + 5 * w - 47 / 84) by ring] at r5
  rw [max_eq_left (show (3 * a + 5 * w - 47 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r5
  have r6 := rows.zero (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r7 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r8 := rows.growthTwo
  have hr9D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr9D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr9D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r9 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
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
  have hr10D1 : (if (2 * a + 2 * w) ≤ (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr10D2 : (if (2 * a + 2 * w) ≤ (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr10D3 : (if (2 * a + 2 * w) ≤ (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r10 := rows.denseThree hD ![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (-8 * a / 3 + 37 / 84) + (2 * a + 2 * w) + (2 * a + 2 * w) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
      simpa only [Fin.sum_univ_four,
        show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-8 * a / 3 + 37 / 84) by rfl,
        show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr10D1, hr10D2, hr10D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r10
  simp only [windowMass,
    show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-8 * a / 3 + 37 / 84) by rfl,
    show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-8 * a / 3 + 37 / 84), (2 * a + 2 * w), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] at r10
  rw [show (-8 * a / 3 + 37 / 84) - a = (-11 * a / 3 + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r10
  have r11 := rows.pair (2 * a + w) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r11
  rw [show (2 * a + w) + (3 * a) - (1 + a) / 2 = (9 * a / 2 + w - 1 / 2) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (9 * a / 2 + w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])),
    add_zero] at r11
  have r12 := rows.pair (-5 * a - 5 * w + 1) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r12
  rw [show (-5 * a - 5 * w + 1) + (2 * a + 2 * w) - (1 + a) / 2 = (-7 * a / 2 - 3 * w + 1 / 2) by ring,
    show (-5 * a - 5 * w + 1) - a = (-6 * a - 5 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_right (show 0 ≤ (-7 * a / 2 - 3 * w + 1 / 2) from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]))] at r12
  have hr13D0 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + 2 * w) ≤ (![(2 * a + 2 * w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(2 * a + 2 * w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
    (by
      have hbudget : (2 * a + 2 * w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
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
    linear_combination (93 / 32 : ℝ) * r0 +
      (67 / 128 : ℝ) * r1 +
      (67 / 128 : ℝ) * r2 +
      (61 / 128 : ℝ) * r3 +
      (67 / 128 : ℝ) * r4 +
      (61 / 128 : ℝ) * r5 +
      (61 / 128 : ℝ) * r6 +
      (67 / 128 : ℝ) * r7 +
      (439 / 128 : ℝ) * r8 +
      (61 / 128 : ℝ) * r9 +
      (61 / 128 : ℝ) * r10 +
      (67 / 128 : ℝ) * r11 +
      (61 / 128 : ℝ) * r12 +
      (67 / 128 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_12 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : 0 ≤ (-a / 2 + w))
    (_hc1 : (a + 6 * w / 7 - 1 / 7) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (-a / 20 - 8 * p + 8 * w / 5 + 13 / 120)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r0 : P (2 * a + w) ≤ P (-5 * a - 5 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r1 := rows.lip (2 * a + w) (-5 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r2 := hL (3 * a) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r3 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  have r4 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r4
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])),
    add_zero] at r4
  have r5 := rows.growthTwo
  have r6 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r6
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r6
  have r7 := rows.pure (37 / 84) (3 * a) (3 * a)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0, _hc1])
  simp only [windowMass] at r7
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring] at r7
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (13 / 120 : ℝ) * r0 +
      (13 / 120 : ℝ) * r1 +
      (3 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (3 : ℝ) * r5 +
      (1 / 3 : ℝ) * r6 +
      (1 : ℝ) * r7
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_13 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (4779965 * a / 4980168 - 41435 * p / 276676 - 31969 * w / 830028 + 168979 / 9960336)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 : P (5 * a / 3) ≤ P (a - w + 5 / 42) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (a - w + 5 / 42) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (31 * a / 12) ≤ P (-23 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (-23 * a / 12 + 37 / 84) ≤ P (8 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.lip (3 * a + w) (-a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (-a + 37 / 84) ≤ P (43 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 := rows.clipped (25 * a / 12) (a + 2 * w)
  rw [show (a + 2 * w) - (25 * a / 12) = (-13 * a / 12 + 2 * w) by ring] at r10
  rw [max_eq_left (show (-13 * a / 12 + 2 * w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r10
  have r11 := rows.zero (a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := rows.zero (7 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r15 := rows.growthTwo
  have r16 := rows.pair (37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r16
  rw [show (37 / 84) + (13 * a / 12) - (1 + a) / 2 = (7 * a / 12 - 5 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (13 * a / 12) - a = (a / 12) by ring,
    max_eq_left (show (7 * a / 12 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r16
  have hr17D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r17
  have hr18D0 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr18D2 : (if (2 * a) ≤ (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (25 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(37 / 84), (37 / 84), (25 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (37 / 84) + (37 / 84) + (25 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(37 / 84), (37 / 84), (25 * a / 12)] : Fin 3 → ℝ) 2 = (25 * a / 12) by rfl] at r18
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (25 * a / 12) - a = (13 * a / 12) by ring] at r18
  have hr19D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr19D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (8 * a / 3) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r19 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (8 * a / 3) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr19D0, hr19D1, hr19D2, hr19D3])
  rw [Fin.sum_univ_four] at r19
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (8 * a / 3)] : Fin 4 → ℝ) 3 = (8 * a / 3) by rfl] at r19
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (8 * a / 3) - a = (5 * a / 3) by ring] at r19
  have hr20D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr20D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr20D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr20D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr20D0, hr20D1, hr20D2, hr20D3])
  rw [Fin.sum_univ_four] at r20
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r20
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r21
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r21
  have hr22D0 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D1 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D2 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr22D3 : (if (2 * a) ≤ (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r22 := rows.denseThree hD ![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (31 * a / 12) + (31 * a / 12) + (31 * a / 12) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 0 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(31 * a / 12), (31 * a / 12), (31 * a / 12), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r22
  rw [show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r22
  have hr23D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr23D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr23D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r23 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (43 * a / 12) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr23D1, hr23D2, hr23D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r23
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 2 = (43 * a / 12) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (43 * a / 12), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] at r23
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r23
  have hr24D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr24D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr24D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r24 := rows.denseThree hD ![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-2 * a + 37 / 84) + (19 * a / 12) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (19 * a / 12) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr24D0, hr24D2, hr24D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (19 * a / 12) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-2 * a + 37 / 84), (19 * a / 12), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r24
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (19 * a / 12) - a = (7 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 4 : ℝ) * r0 +
      (1 / 4 : ℝ) * r1 +
      (1 / 4 : ℝ) * r2 +
      (1 / 4 : ℝ) * r3 +
      (1 / 4 : ℝ) * r4 +
      (31969 / 830028 : ℝ) * r5 +
      (1 / 4 : ℝ) * r6 +
      (1 / 4 : ℝ) * r7 +
      (31969 / 830028 : ℝ) * r8 +
      (18434 / 69169 : ℝ) * r9 +
      (1 / 4 : ℝ) * r10 +
      (1 / 4 : ℝ) * r11 +
      (9217 / 69169 : ℝ) * r12 +
      (4567 / 276676 : ℝ) * r13 +
      (41518 / 69169 : ℝ) * r14 +
      (1 / 4 : ℝ) * r15 +
      (1 / 4 : ℝ) * r16 +
      (1 / 4 : ℝ) * r17 +
      (1 / 4 : ℝ) * r18 +
      (1 / 4 : ℝ) * r19 +
      (23167 / 830028 : ℝ) * r20 +
      (69335 / 1245042 : ℝ) * r21 +
      (4567 / 830028 : ℝ) * r22 +
      (9217 / 69169 : ℝ) * r23 +
      (4567 / 276676 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_14 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 4))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 : P (-3 * a + 37 / 84) ≤ P (19 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (5 * a / 3) ≤ P (4 * w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (4 * w) ≤ P (a + 2 * w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (a + 2 * w) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (2 * a + 2 * w) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 := rows.clipped (37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (37 / 84) = (3 * a + 3 * w - 37 / 84) by ring] at r7
  rw [max_eq_left (show (3 * a + 3 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r7
  have r8 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 := rows.growthTwo
  have r10 := rows.growthThree
  have r11 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r11
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r11
  have hr12D0 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr12D1 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr12D2 : (if (2 * a + w / 4) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 4) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4609 / 31 : ℝ) * r0 +
      (4609 / 31 : ℝ) * r1 +
      (4609 / 31 : ℝ) * r2 +
      (4609 / 31 : ℝ) * r3 +
      (4609 / 31 : ℝ) * r4 +
      (9249 / 31 : ℝ) * r5 +
      (9249 / 31 : ℝ) * r6 +
      (4609 / 31 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (13889 / 31 : ℝ) * r9 +
      (4609 / 31 : ℝ) * r10 +
      (4640 / 31 : ℝ) * r11 +
      (4640 / 31 : ℝ) * r12
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_15 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 4))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (112385 * a / 496 - 1110365 * p / 496 - 37 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 := hL (-3 * a + 37 / 84) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (5 * a / 3) ≤ P (4 * w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (4 * w) ≤ P (a + 2 * w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (a + 2 * w) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-2 * a + 37 / 84) ≤ P (31 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (2 * a + 2 * w) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 := rows.clipped (37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (37 / 84) = (3 * a + 3 * w - 37 / 84) by ring] at r8
  rw [max_eq_left (show (3 * a + 3 * w - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]))] at r8
  have r9 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 := rows.growthTwo
  have r11 := rows.growthThree
  have r12 := rows.pair (31 * a / 12) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r12
  rw [show (31 * a / 12) + (3 * a) - (1 + a) / 2 = (61 * a / 12 - 1 / 2) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (61 * a / 12 - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r12
  have hr13D0 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + w / 2) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    (by
      have hbudget : (-a + 37 / 84) + (37 / 84) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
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
      (73859 / 496 : ℝ) * r1 +
      (73859 / 496 : ℝ) * r2 +
      (73859 / 496 : ℝ) * r3 +
      (73859 / 496 : ℝ) * r4 +
      (74107 / 248 : ℝ) * r5 +
      (74355 / 496 : ℝ) * r6 +
      (74107 / 248 : ℝ) * r7 +
      (73859 / 496 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (222569 / 496 : ℝ) * r10 +
      (73859 / 496 : ℝ) * r11 +
      (74355 / 496 : ℝ) * r12 +
      (74355 / 496 : ℝ) * r13
  exact hbound.trans hcost

end O2MiddleCertificatesCell03

end Erdos361.Row6
