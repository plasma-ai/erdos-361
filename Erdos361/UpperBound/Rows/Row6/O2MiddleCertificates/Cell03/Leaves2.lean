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

set_option maxHeartbeats 1000000 in
theorem middle_leaf_16 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 : P (-3 * a + 37 / 84) ≤ P (19 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (5 * a / 3) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (-17 * a / 6 + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (7 * a / 4) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (a + 2 * w) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 : P (2 * a + 2 * w) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 : P (3 * a + 3 * w) ≤ P (37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.growthTwo
  have r15 := rows.growthThree
  have r16 := rows.pair (-2 * a + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r16
  rw [show (-2 * a + 37 / 84) + (3 * a) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (a / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r16
  have hr17D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr17D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4609 / 31 : ℝ) * r0 +
      (4609 / 31 : ℝ) * r1 +
      (4609 / 31 : ℝ) * r2 +
      (4609 / 31 : ℝ) * r3 +
      (4609 / 31 : ℝ) * r4 +
      (4609 / 31 : ℝ) * r5 +
      (4609 / 31 : ℝ) * r6 +
      (4609 / 31 : ℝ) * r7 +
      (4609 / 31 : ℝ) * r8 +
      (4640 / 31 : ℝ) * r9 +
      (4609 / 31 : ℝ) * r10 +
      (9249 / 31 : ℝ) * r11 +
      (4609 / 31 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (13889 / 31 : ℝ) * r14 +
      (4609 / 31 : ℝ) * r15 +
      (4640 / 31 : ℝ) * r16 +
      (4640 / 31 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_17 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (_hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (6960 * a / 31 - 69290 * p / 31)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 : P (-3 * a + 37 / 84) ≤ P (19 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (5 * a / 3) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (-17 * a / 6 + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (7 * a / 4) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (a + 2 * w) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 : P (2 * a + 2 * w) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 : P (3 * a + 3 * w) ≤ P (37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.growthTwo
  have r15 := rows.growthThree
  have r16 := rows.pair (-2 * a + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r16
  rw [show (-2 * a + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-a / 2 + 2 * w - 5 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-a / 2 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r16
  have hr17D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
    exact ite_eq_left h
  have hr17D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (37 / 84), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4609 / 31 : ℝ) * r0 +
      (4609 / 31 : ℝ) * r1 +
      (4609 / 31 : ℝ) * r2 +
      (4609 / 31 : ℝ) * r3 +
      (4609 / 31 : ℝ) * r4 +
      (4609 / 31 : ℝ) * r5 +
      (4609 / 31 : ℝ) * r6 +
      (4609 / 31 : ℝ) * r7 +
      (4609 / 31 : ℝ) * r8 +
      (9280 / 31 : ℝ) * r9 +
      (4609 / 31 : ℝ) * r10 +
      (4609 / 31 : ℝ) * r11 +
      (4609 / 31 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (13889 / 31 : ℝ) * r14 +
      (4609 / 31 : ℝ) * r15 +
      (4640 / 31 : ℝ) * r16 +
      (4640 / 31 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem middle_leaf_18 (rows : O2MiddleRows P a p w)
    (hlo : 193 / 2000 ≤ a) (hhi : a ≤ 97 / 1000) (gates : O2MiddleGates a p w)
    (_hc0 : (-a / 2 + w) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR⟩
  let cost : ℝ := (616165 * a / 1592 - 6006835 * p / 1592 - 37 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r0 := hL (-3 * a + 37 / 84) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r1 : P (19 * a / 12) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r2 : P (-35 * a / 12 + 37 / 84) ≤ P (5 * a / 3) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r3 : P (5 * a / 3) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r4 : P (-17 * a / 6 + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r5 : P (7 * a / 4) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r6 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r7 : P (-8 * a - w + 1) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r8 : P (23 * a / 12) ≤ P (-31 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r9 : P (a + 2 * w) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r10 : P (-31 * a / 12 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r11 : P (-2 * a + 37 / 84) ≤ P (31 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r12 : P (2 * a + 2 * w) ≤ P (3 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r13 : P (3 * a + 3 * w) ≤ P (37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  have r15 := rows.growthTwo
  have r16 := rows.growthThree
  have r17 := rows.pair (31 * a / 12) (3 * a) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r17
  rw [show (31 * a / 12) + (3 * a) - (1 + a) / 2 = (61 * a / 12 - 1 / 2) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a) - a = (2 * a) by ring,
    max_eq_left (show (61 * a / 12 - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])),
    add_zero] at r17
  have r18 := rows.pure (-a + 37 / 84) (-a + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r18
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r18
  have r19 := rows.pure (37 / 84) (2 * a + 2 * w) (2 * a + 2 * w)
    (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0]) (by linarith only [hlo, hhi, hfloor, hspan₁, hspan₂, hwidth, h₈, h₉, hKR, _hc0])
  simp only [windowMass] at r19
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r19
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (666011 / 3184 : ℝ) * r1 +
      (666011 / 3184 : ℝ) * r2 +
      (666011 / 3184 : ℝ) * r3 +
      (666011 / 3184 : ℝ) * r4 +
      (666011 / 3184 : ℝ) * r5 +
      (666011 / 3184 : ℝ) * r6 +
      (666011 / 3184 : ℝ) * r7 +
      (666011 / 3184 : ℝ) * r8 +
      (669195 / 1592 : ℝ) * r9 +
      (666011 / 3184 : ℝ) * r10 +
      (669195 / 3184 : ℝ) * r11 +
      (667603 / 1592 : ℝ) * r12 +
      (666011 / 3184 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (668399 / 796 : ℝ) * r15 +
      (666011 / 3184 : ℝ) * r16 +
      (669195 / 3184 : ℝ) * r17 +
      (223065 / 3184 : ℝ) * r18 +
      (669195 / 3184 : ℝ) * r19
  exact hbound.trans hcost

end O2MiddleCertificatesCell03

end Erdos361.Row6
