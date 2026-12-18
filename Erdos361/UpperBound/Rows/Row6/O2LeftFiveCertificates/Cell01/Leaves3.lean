module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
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


namespace O2LeftFiveCertificatesCell01

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_24 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (2473 * a / 4704 + 625 / 10976)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 : P (-3 * a + 37 / 84) ≤ P (-9 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 : P (-9 * a + 1) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 : P (-17 * a / 6 + 37 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 : P (2 * a + 2 * w) ≤ P (7 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.lip (-4 * a - 3 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := clipped_slope rows.monotone hL (2 * a) (-11 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-11 * a / 4 + 37 / 84) - (2 * a)) = (-57 * a / 32 + 37 / 224) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-57 * a / 32 + 37 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r10
  have r11 := rows.clipped (8 * a - 9 / 28) (-4 * a - 3 * w + 1)
  rw [show (-4 * a - 3 * w + 1) - (8 * a - 9 / 28) = (-12 * a - 3 * w + 37 / 28) by ring] at r11
  rw [max_eq_right (show 0 ≤ (-12 * a - 3 * w + 37 / 28) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r11
  have r12 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r12
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r12
  have r13 := clipped_slope rows.monotone rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-6 * a - 5 * w + 1) - (-11 * a / 3 + 37 / 84)) = (-7 * a / 24 - 5 * w / 8 + 47 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (-7 * a / 24 - 5 * w / 8 + 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r13
  have r14 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r19
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r19
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r19
  have hr20D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr20D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr20D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr20D0, hr20D1, hr20D2])
  rw [Fin.sum_univ_three] at r20
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.growthTwo
  have hr22D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr22D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr22D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr22D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (7 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r22 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (7 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] at r22
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (7 * a - 9 / 28) - a = (6 * a - 9 / 28) by ring] at r22
  have hr23D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr23D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr23D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr23D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (6 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r23 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (6 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr23D0, hr23D1, hr23D2, hr23D3])
  rw [Fin.sum_univ_four] at r23
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] at r23
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (6 * a - 9 / 28) - a = (5 * a - 9 / 28) by ring] at r23
  have hr24D0 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-3 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr24D1 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr24D2 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr24D3 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (8 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r24 := rows.denseFour hD4 ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (8 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr24D0, hr24D1, hr24D2, hr24D3])
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] at r24
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (8 * a - 9 / 28) - a = (7 * a - 9 / 28) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 49 : ℝ) * r0 +
      (8 / 49 : ℝ) * r1 +
      (8 / 49 : ℝ) * r2 +
      (8 / 49 : ℝ) * r3 +
      (5 / 49 : ℝ) * r4 +
      (5 / 49 : ℝ) * r5 +
      (5 / 49 : ℝ) * r6 +
      (5 / 49 : ℝ) * r7 +
      (5 / 49 : ℝ) * r8 +
      (3 / 49 : ℝ) * r9 +
      (5 / 49 : ℝ) * r10 +
      (3 / 49 : ℝ) * r11 +
      (8 / 49 : ℝ) * r12 +
      (8 / 49 : ℝ) * r13 +
      (23 / 49 : ℝ) * r14 +
      (3 / 49 : ℝ) * r15 +
      (8 / 49 : ℝ) * r16 +
      (-23 / 49 : ℝ) * r17 +
      (38 / 49 : ℝ) * r18 +
      (23 / 49 : ℝ) * r19 +
      (38 / 147 : ℝ) * r20 +
      (5 / 49 : ℝ) * r21 +
      (8 / 49 : ℝ) * r22 +
      (8 / 49 : ℝ) * r23 +
      (3 / 49 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_25 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := hL4 (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := hL4 (-19 * a / 6 + 37 / 84) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := hL4 (-a + 6 / 25) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r10
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r10
  have r11 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r15
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    add_zero] at r15
  have r16 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r16
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r16
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r16
  have hr17D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr17D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr17D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 2 : ℝ) * r0 +
      (1 / 2 : ℝ) * r1 +
      (1 / 2 : ℝ) * r2 +
      (1 / 2 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (1 / 2 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 2 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 / 2 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11 +
      (1 / 2 : ℝ) * r12 +
      (-1 / 2 : ℝ) * r13 +
      (1 / 2 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15 +
      (1 / 2 : ℝ) * r16 +
      (1 / 3 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_26 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (250931059 * a / 8483909184 - 6861393 * w / 117832072 + 305284297 / 2827969728) +
      (1 / 2) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-15 * a / 4 + 37 / 84) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-11 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-43 * a / 12 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 * a / 4) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-7 * a / 2 + 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (2 * w) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (19 * a / 12) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (-19 * a / 6 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (5 * a / 3) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := clipped_slope rows.monotone rows.purity (-9 * a - w + 1) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((13 * a / 12) - (-9 * a - w + 1)) = (121 * a / 96 + w / 8 - 1 / 8) by ring] at r18
  rw [max_eq_right (show 0 ≤ (121 * a / 96 + w / 8 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r18
  have r19 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r19
  have r20 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((19 * a / 12) - (-7 * a - 3 * w + 1)) = (103 * a / 32 + 9 * w / 8 - 3 / 8) by ring] at r20
  rw [max_eq_left (show (103 * a / 32 + 9 * w / 8 - 3 / 8) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r20
  have r21 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r21
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r21
  have r22 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r26
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    add_zero] at r26
  have r27 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r27
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r27
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r27
  have hr28D0 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr28D1 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr28D2 : (if (2 * a + 2 * w) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + 2 * w) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r28 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr28D0, hr28D1, hr28D2])
  rw [Fin.sum_univ_three] at r28
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r28
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r28
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 2 : ℝ) * r0 +
      (1 / 2 : ℝ) * r1 +
      (1 / 2 : ℝ) * r2 +
      (1 / 2 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (1 / 2 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 2 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 / 2 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11 +
      (52054643 / 132561081 : ℝ) * r12 +
      (28451795 / 265122162 : ℝ) * r13 +
      (1 / 2 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15 +
      (1 / 2 : ℝ) * r16 +
      (1 / 2 : ℝ) * r17 +
      (1 / 2 : ℝ) * r18 +
      (1 / 2 : ℝ) * r19 +
      (28451795 / 265122162 : ℝ) * r20 +
      (1 / 2 : ℝ) * r21 +
      (1 / 2 : ℝ) * r22 +
      (1 / 2 : ℝ) * r23 +
      (-1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 / 2 : ℝ) * r26 +
      (1 / 2 : ℝ) * r27 +
      (1 / 3 : ℝ) * r28
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_27 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-30007 * a / 80480 - 7 * p / 8 - 2069 * w / 32192 + 2083183 / 13520640)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r0 := rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (13 * a / 12) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (7 * a / 6) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (5 * a / 4) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 / 42) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (4 * a / 3) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-8 * a - 2 * w + 1) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (2 * w) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (-9 * a / 4 + 37 / 84) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (-a / 2 + 47 / 168) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (31 * a / 12) (-13 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (-6 * a - 3 * w + 1) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (8 * a / 3) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := hL (-25 * a / 12 + 37 / 84) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 := hL (2 * a + w) (11 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := hL (11 * a / 4) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.lip (4 * a + w) (19 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.lip (19 * a / 4) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := clipped_slope rows.monotone hL (-6 * a - 3 * w + 1) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((8 * a / 3) - (-6 * a - 3 * w + 1)) = (13 * a / 4 + 9 * w / 8 - 3 / 8) by ring] at r26
  rw [max_eq_right (show 0 ≤ (13 * a / 4 + 9 * w / 8 - 3 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r26
  have r27 := clipped_slope rows.monotone rows.purity (-15 * a / 4 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((13 * a / 12) - (-15 * a / 4 + 37 / 84)) = (29 * a / 48 - 37 / 672) by ring] at r27
  rw [max_eq_right (show 0 ≤ (29 * a / 48 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r27
  have r28 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 := rows.donor (7 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r32 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r33
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r33
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r33
  have hr34D0 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr34D1 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr34D2 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr34D3 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r34 := rows.denseFour hD4 ![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr34D0, hr34D1, hr34D2, hr34D3])
  rw [Fin.sum_univ_four] at r34
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-a + 37 / 84), (-a + 37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r34
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r34
  have hr35D0 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr35D1 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr35D2 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have hr35D3 : (if (3 / 20) ≤ (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r35 := rows.denseFour hD4 ![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (-2 * a + 37 / 84) + (37 / 84) + (a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr35D0, hr35D1, hr35D2, hr35D3])
  rw [Fin.sum_univ_four] at r35
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 2 = (37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (-2 * a + 37 / 84), (37 / 84), (a + w)] : Fin 4 → ℝ) 3 = (a + w) by rfl] at r35
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (a + w) - a = (w) by ring] at r35
  have r36 := rows.repeated 1 (a + w) (19 * a / 4) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (19 * a / 4) (w) = (17 * a / 4 + 3 * w / 2 - 1 / 2) by
    unfold repeatedSlotCost; norm_num; ring] at r36
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r36
  rw [show (a + w) - a = (w) by ring,
    show (19 * a / 4) - a = (15 * a / 4) by ring,
    max_eq_left (show (17 * a / 4 + 3 * w / 2 - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    zero_div,
    add_zero] at r36
  have hr37D0 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr37D1 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr37D2 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr37D3 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r37 := rows.denseFour hD4 ![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (a + w) + (31 * a / 12) + (3 * a + w) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 0 = (a + w) by rfl,
        show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr37D0, hr37D1, hr37D2, hr37D3])
  rw [Fin.sum_univ_four] at r37
  simp only [windowMass,
    show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 0 = (a + w) by rfl,
    show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(a + w), (31 * a / 12), (3 * a + w), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] at r37
  rw [show (a + w) - a = (w) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r37
  have hr38D0 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr38D1 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr38D2 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr38D3 : (if (3 / 20) ≤ (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r38 := rows.denseFour hD4 ![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (a + w) + (31 * a / 12) + (11 * a / 4) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 0 = (a + w) by rfl,
        show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr38D0, hr38D1, hr38D2, hr38D3])
  rw [Fin.sum_univ_four] at r38
  simp only [windowMass,
    show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 0 = (a + w) by rfl,
    show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(a + w), (31 * a / 12), (11 * a / 4), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r38
  rw [show (a + w) - a = (w) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r38
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3 / 4 : ℝ) * r0 +
      (3 / 4 : ℝ) * r1 +
      (3 / 4 : ℝ) * r2 +
      (3 / 4 : ℝ) * r3 +
      (3 / 4 : ℝ) * r4 +
      (3 / 4 : ℝ) * r5 +
      (3 / 4 : ℝ) * r6 +
      (3 / 4 : ℝ) * r7 +
      (3 / 4 : ℝ) * r8 +
      (3 / 4 : ℝ) * r9 +
      (3 / 4 : ℝ) * r10 +
      (3 / 4 : ℝ) * r11 +
      (3 / 4 : ℝ) * r12 +
      (2069 / 10060 : ℝ) * r13 +
      (2069 / 10060 : ℝ) * r14 +
      (1369 / 2515 : ℝ) * r15 +
      (1369 / 2515 : ℝ) * r16 +
      (3 / 4 : ℝ) * r17 +
      (3 / 4 : ℝ) * r18 +
      (40473 / 70420 : ℝ) * r19 +
      (6171 / 35210 : ℝ) * r20 +
      (6171 / 35210 : ℝ) * r21 +
      (13021 / 20120 : ℝ) * r22 +
      (13021 / 20120 : ℝ) * r23 +
      (2069 / 20120 : ℝ) * r24 +
      (2069 / 10060 : ℝ) * r25 +
      (6171 / 35210 : ℝ) * r26 +
      (3 / 4 : ℝ) * r27 +
      (9 / 8 : ℝ) * r28 +
      (3 / 4 : ℝ) * r29 +
      (-9 / 8 : ℝ) * r30 +
      (2069 / 20120 : ℝ) * r31 +
      (2961 / 20120 : ℝ) * r32 +
      (13021 / 40240 : ℝ) * r33 +
      (7991 / 20120 : ℝ) * r34 +
      (2961 / 20120 : ℝ) * r35 +
      (2069 / 40240 : ℝ) * r36 +
      (2069 / 20120 : ℝ) * r37 +
      (2069 / 20120 : ℝ) * r38
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_28 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : 0 ≤ (-7 * a / 15 - w + 47 / 420))
    (_hc5 : (a + 30 * w / 43 - 6 / 43) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-2472024949 * a / 361896 - 125983147 * p / 16853 - 5377817979 * w / 2292008 + 169083794147 / 192528672) +
      (188002612 / 286501) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (126000000 / 16853) * max 0 (-17 * a / 96 + w / 4)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-15 * a / 4 + 37 / 84) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (7 * a / 6) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.lip (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-43 * a / 12 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 * a / 4) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-7 * a / 2 + 37 / 84) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (4 * a / 3) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-8 * a - 2 * w + 1) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (2 * w) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL4 (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL4 (19 * a / 12) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL4 (-19 * a / 6 + 37 / 84) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (5 * a / 3) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (-6 * a - 5 * w + 1)) = (29 * a / 96 + 5 * w / 8 - 47 / 672) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (17 * a / 12) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((2 * w) - (17 * a / 12)) = (-17 * a / 96 + w / 4) by ring] at r22
  have r23 := clipped_slope rows.monotone rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (-9 * a - w + 1)) = (2 * a / 3 + w / 8 - 47 / 672) by ring] at r23
  rw [max_eq_right (show 0 ≤ (2 * a / 3 + w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r23
  have r24 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r27
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (126000000 / 16853 : ℝ) * r0 +
      (126000000 / 16853 : ℝ) * r1 +
      (126000000 / 16853 : ℝ) * r2 +
      (1953997388 / 286501 : ℝ) * r3 +
      (188002612 / 286501 : ℝ) * r4 +
      (126000000 / 16853 : ℝ) * r5 +
      (126000000 / 16853 : ℝ) * r6 +
      (126000000 / 16853 : ℝ) * r7 +
      (126000000 / 16853 : ℝ) * r8 +
      (126000000 / 16853 : ℝ) * r9 +
      (126000000 / 16853 : ℝ) * r10 +
      (126000000 / 16853 : ℝ) * r11 +
      (126000000 / 16853 : ℝ) * r12 +
      (126000000 / 16853 : ℝ) * r13 +
      (126000000 / 16853 : ℝ) * r14 +
      (126000000 / 16853 : ℝ) * r15 +
      (126000000 / 16853 : ℝ) * r16 +
      (126000000 / 16853 : ℝ) * r17 +
      (126000000 / 16853 : ℝ) * r18 +
      (126000000 / 16853 : ℝ) * r19 +
      (126000000 / 16853 : ℝ) * r20 +
      (188002612 / 286501 : ℝ) * r21 +
      (126000000 / 16853 : ℝ) * r22 +
      (126000000 / 16853 : ℝ) * r23 +
      (126000000 / 16853 : ℝ) * r24 +
      (-126000000 / 16853 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_29 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (a / 5 + p - w / 5 + 37 / 420)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hr3D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr3D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr3D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r3 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr3D0, hr3D1, hr3D2])
  rw [Fin.sum_univ_three] at r3
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r3
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r3
  have hr4D0 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr4D1 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr4D2 : (if (2 * a) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r4 := rows.denseThree hD ![(2 * a + w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (2 * a + w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr4D0, hr4D1, hr4D2])
  rw [Fin.sum_univ_three] at r4
  simp only [windowMass,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r4
  rw [show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r4
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 5 : ℝ) * r0 +
      (1 / 5 : ℝ) * r1 +
      (4 / 5 : ℝ) * r2 +
      (4 / 5 : ℝ) * r3 +
      (1 / 5 : ℝ) * r4
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_30 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.purity (-15 * a / 4 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r4 := hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r5 := hL (-19 * a / 6 + 37 / 84) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r6 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r7 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r8 := clipped_slope rows.monotone rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-15 * a / 4 + 37 / 84) - (a)) = (-19 * a / 32 + 37 / 672) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r8
  have r9 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r9
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hr13D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr13D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr13D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r13 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr13D0, hr13D1, hr13D2])
  rw [Fin.sum_univ_three] at r13
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r13
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (129047 / 129936 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (-889 / 129936 : ℝ) * r11 +
      (889 / 129936 : ℝ) * r12 +
      (1 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_31 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (_hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-129047 * a / 86624 + 889 * w / 346496 + 7113587 / 29105664)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.purity (-15 * a / 4 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.purity (-9 * a - w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r3 := rows.purity (-11 * a / 3 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r5 := rows.purity (-10 * a / 3 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r6 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r7 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r8 := hL (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r9 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r10 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r11 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r12 := clipped_slope rows.monotone rows.purity (a) (-15 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-15 * a / 4 + 37 / 84) - (a)) = (-19 * a / 32 + 37 / 672) by ring] at r12
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r12
  have r13 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (13 * a / 12)) = (-19 * a / 32 + 37 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r13
  have r14 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (7 * a / 6)) = (-19 * a / 32 + 37 / 672) by ring] at r14
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r14
  have r15 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-8 * a - 2 * w + 1) - (-7 * a / 2 + 37 / 84)) = (-9 * a / 16 - w / 4 + 47 / 672) by ring] at r15
  rw [max_eq_right (show 0 ≤ (-9 * a / 16 - w / 4 + 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r15
  have r16 := clipped_slope rows.monotone rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (3 * a / 2)) = (-19 * a / 32 + 37 / 672) by ring] at r16
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r16
  have r17 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r17
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r17
  have r18 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r19 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r20 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have hr21D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr21D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr21D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r21 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr21D0, hr21D1, hr21D2])
  rw [Fin.sum_univ_three] at r21
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r21
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r21
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (5893 / 8025 : ℝ) * r0 +
      (2132 / 8025 : ℝ) * r1 +
      (2132 / 8025 : ℝ) * r2 +
      (5893 / 8025 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (129047 / 129936 : ℝ) * r11 +
      (5893 / 8025 : ℝ) * r12 +
      (5893 / 8025 : ℝ) * r13 +
      (5893 / 8025 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (-889 / 129936 : ℝ) * r19 +
      (889 / 129936 : ℝ) * r20 +
      (1 : ℝ) * r21
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_32 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-41 * a / 234 + 671 / 5460)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.purity (a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.purity (-8 * a - 2 * w + 1) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r4 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r5 := hL4 (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r6 := hL4 (19 * a / 12) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r7 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r8 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r9 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r10 := clipped_slope rows.monotone rows.purity (3 * a / 2) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (3 * a / 2)) = (-19 * a / 32 + 37 / 672) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-19 * a / 32 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r10
  have r11 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r15 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  simp only [windowMass] at r15
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])),
    add_zero] at r15
  have r16 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r16
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r16
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])),
    zero_div,
    add_zero] at r16
  have hr17D0 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr17D1 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr17D2 : (if (6 / 25) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r17
  have hr18D0 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr18D1 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr18D2 : (if (6 / 25) ≤ (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(2 * a + w), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (2 * a + w) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (2 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(2 * a + w), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r18
  rw [show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r18
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 13 : ℝ) * r0 +
      (8 / 13 : ℝ) * r1 +
      (8 / 13 : ℝ) * r2 +
      (39032 / 104325 : ℝ) * r3 +
      (1936 / 8025 : ℝ) * r4 +
      (8 / 13 : ℝ) * r5 +
      (8 / 13 : ℝ) * r6 +
      (8 / 13 : ℝ) * r7 +
      (8 / 13 : ℝ) * r8 +
      (3 / 13 : ℝ) * r9 +
      (39032 / 104325 : ℝ) * r10 +
      (5 / 13 : ℝ) * r11 +
      (8 / 13 : ℝ) * r12 +
      (-10 / 13 : ℝ) * r13 +
      (10 / 13 : ℝ) * r14 +
      (5 / 13 : ℝ) * r15 +
      (5 / 13 : ℝ) * r16 +
      (10 / 39 : ℝ) * r17 +
      (3 / 13 : ℝ) * r18
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_33 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hD4 : T7.DenseBelow P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (899 * a / 1568 + 5 * w / 49 + 1499 / 32928)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r3 := rows.purity (-13 * a / 4 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r4 : P (-3 * a + 37 / 84) ≤ P (-9 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r5 : P (-9 * a + 1) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r6 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r7 : P (-17 * a / 6 + 37 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r8 : P (2 * a + 2 * w) ≤ P (7 * a - 9 / 28) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r9 := rows.lip (-4 * a - 3 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r10 := clipped_slope rows.monotone hL (2 * a) (-11 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (3 / 8) * ((-11 * a / 4 + 37 / 84) - (2 * a)) = (-57 * a / 32 + 37 / 224) by ring] at r10
  rw [max_eq_right (show 0 ≤ (-57 * a / 32 + 37 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r10
  have r11 := rows.clipped (8 * a - 9 / 28) (-4 * a - 3 * w + 1)
  rw [show (-4 * a - 3 * w + 1) - (8 * a - 9 / 28) = (-12 * a - 3 * w + 37 / 28) by ring] at r11
  rw [max_eq_right (show 0 ≤ (-12 * a - 3 * w + 37 / 28) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r11
  have r12 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r12
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r12
  have r13 := clipped_slope rows.monotone rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-6 * a - 5 * w + 1) - (-11 * a / 3 + 37 / 84)) = (-7 * a / 24 - 5 * w / 8 + 47 / 672) by ring] at r13
  rw [max_eq_left (show (-7 * a / 24 - 5 * w / 8 + 47 / 672) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r13
  have r14 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r15 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r19 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r19
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r19
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])),
    zero_div,
    add_zero] at r19
  have hr20D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr20D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr20D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r20 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr20D0, hr20D1, hr20D2])
  rw [Fin.sum_univ_three] at r20
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r20
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r20
  have r21 := rows.growthTwo
  have hr22D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr22D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr22D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr22D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (7 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r22 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (7 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr22D0, hr22D1, hr22D2, hr22D3])
  rw [Fin.sum_univ_four] at r22
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] at r22
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (7 * a - 9 / 28) - a = (6 * a - 9 / 28) by ring] at r22
  have hr23D0 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr23D1 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr23D2 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr23D3 : (if (3 / 20) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (6 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r23 := rows.denseFour hD4 ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (6 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr23D0, hr23D1, hr23D2, hr23D3])
  rw [Fin.sum_univ_four] at r23
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] at r23
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (6 * a - 9 / 28) - a = (5 * a - 9 / 28) by ring] at r23
  have hr24D0 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-3 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr24D1 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr24D2 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr24D3 : (if (3 / 20) ≤ (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 / 20) : ℝ) ≤ (8 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r24 := rows.denseFour hD4 ![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (8 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr24D0, hr24D1, hr24D2, hr24D3])
  rw [Fin.sum_univ_four] at r24
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (8 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (8 * a - 9 / 28) by rfl] at r24
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (8 * a - 9 / 28) - a = (7 * a - 9 / 28) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8 / 49 : ℝ) * r0 +
      (8 / 49 : ℝ) * r1 +
      (8 / 49 : ℝ) * r2 +
      (8 / 49 : ℝ) * r3 +
      (5 / 49 : ℝ) * r4 +
      (5 / 49 : ℝ) * r5 +
      (5 / 49 : ℝ) * r6 +
      (5 / 49 : ℝ) * r7 +
      (5 / 49 : ℝ) * r8 +
      (3 / 49 : ℝ) * r9 +
      (5 / 49 : ℝ) * r10 +
      (3 / 49 : ℝ) * r11 +
      (8 / 49 : ℝ) * r12 +
      (8 / 49 : ℝ) * r13 +
      (23 / 49 : ℝ) * r14 +
      (3 / 49 : ℝ) * r15 +
      (8 / 49 : ℝ) * r16 +
      (-23 / 49 : ℝ) * r17 +
      (38 / 49 : ℝ) * r18 +
      (23 / 49 : ℝ) * r19 +
      (38 / 147 : ℝ) * r20 +
      (5 / 49 : ℝ) * r21 +
      (8 / 49 : ℝ) * r22 +
      (8 / 49 : ℝ) * r23 +
      (3 / 49 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_34 (rows : O2LeftRows P a p w)
    (hlo : 4633 / 50000 ≤ a) (hhi : a ≤ 93 / 1000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a + 37 / 399))
    (_hc1 : 0 ≤ (3 * a / 4 - w))
    (_hc2 : (a + 12 * w / 17 - 12 / 85) ≤ 0)
    (_hc3 : 0 ≤ (a + 12 * w / 121 - 12 / 121))
    (_hc4 : (-7 * a / 15 - w + 47 / 420) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    (hL4 : T7.SlopeUpTo P (5 / 18) (3 / 20))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (11 * a / 144 + 671 / 6720)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r0 := rows.purity (a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r1 := rows.purity (-6 * a - 5 * w + 1) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r2 := rows.purity (-10 * a / 3 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r3 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r4 := hL4 (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r5 := hL4 (-19 * a / 6 + 37 / 84) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r6 := hL4 (-a + 6 / 25) (3 / 20) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r7 := hL (3 / 20) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r8 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r9 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r10 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-8 * a - 2 * w + 1)) = (7 * a / 12 + w / 4 - 47 / 672) by ring] at r10
  rw [max_eq_right (show 0 ≤ (7 * a / 12 + w / 4 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]))] at r10
  have r11 := rows.zero (w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  have r15 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
  simp only [windowMass] at r15
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])),
    add_zero] at r15
  have r16 := rows.repeated 1 (a + w) (37 / 84) (w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4]) (by norm_num) (by rw [show (a + w) - a = (w) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (a + w) (37 / 84) (w) = (-a / 2 + 3 * w / 2 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r16
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r16
  rw [show (a + w) - a = (w) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (-a / 2 + 3 * w / 2 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])),
    zero_div,
    add_zero] at r16
  have hr17D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr17D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have hr17D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    exact ite_eq_left h
  have r17 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr17D0, hr17D1, hr17D2])
  rw [Fin.sum_univ_three] at r17
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r17
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 / 2 : ℝ) * r0 +
      (1 / 2 : ℝ) * r1 +
      (1 / 2 : ℝ) * r2 +
      (1 / 2 : ℝ) * r3 +
      (1 / 2 : ℝ) * r4 +
      (1 / 2 : ℝ) * r5 +
      (1 / 2 : ℝ) * r6 +
      (1 / 2 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (1 / 2 : ℝ) * r9 +
      (1 / 2 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11 +
      (1 / 2 : ℝ) * r12 +
      (-1 / 2 : ℝ) * r13 +
      (1 / 2 : ℝ) * r14 +
      (1 / 2 : ℝ) * r15 +
      (1 / 2 : ℝ) * r16 +
      (1 / 3 : ℝ) * r17
  exact hbound.trans hcost

end O2LeftFiveCertificatesCell01

end Erdos361.Row6
