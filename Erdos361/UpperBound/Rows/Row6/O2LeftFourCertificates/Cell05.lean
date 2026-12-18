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


set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-2291081 * a / 2519496 - 118455 * p / 34993 + 4827 * w / 9998 + 1013699 / 5038992) +
      (48469 / 34993) * max 0 (-7 * a / 12 + 37 / 672) +
      (55861 / 104979) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (1366 / 14997) * max 0 (-14 * a / 3 + 37 / 84) +
      (20432 / 104979) * max 0 (-26 * a / 3 - w + 37 / 42)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (5 / 42) (26 * a / 3 + 3 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-6 * a - 5 * w + 1) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := rows.lip (5 * a - 9 / 28) (-3 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.lip (-3 * a - 2 * w + 47 / 84) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 : P (-3 * a + 37 / 84) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 : P (-35 * a / 12 + 37 / 84) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 : P (-17 * a / 6 + 37 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r15 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.lip (6 * a - 9 / 28) (-2 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 := rows.lip (-2 * a - 2 * w + 47 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 := rows.lip (-6 * a - 2 * w + 1) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r20 := rows.lip (-5 * a - 3 * w + 1) (11 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r22 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r22
  have r23 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r23
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r23
  have r24 := rows.clipped (-4 * a / 3 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-4 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r24
  have r25 := rows.clipped (14 * a / 3) (37 / 84)
  rw [show (37 / 84) - (14 * a / 3) = (-14 * a / 3 + 37 / 84) by ring] at r25
  have r26 := rows.clipped (-7 * a / 3 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-7 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r26
  have r27 := rows.clipped (29 * a / 3 + 3 * w - 37 / 42) (a + 2 * w)
  rw [show (a + 2 * w) - (29 * a / 3 + 3 * w - 37 / 42) = (-26 * a / 3 - w + 37 / 42) by ring] at r27
  have r28 := rows.clipped (-4 * a - 3 * w + 1) (37 / 84)
  rw [show (37 / 84) - (-4 * a - 3 * w + 1) = (4 * a + 3 * w - 47 / 84) by ring] at r28
  rw [max_eq_right (show 0 ≤ (4 * a + 3 * w - 47 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r28
  have r29 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r30 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r31 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r32 := rows.growthTwo
  have hr33D0 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr33D1 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr33D2 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr33D3 : (if (2 * a) ≤ (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (14 * a / 3) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r33 := rows.denseThree hD ![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-7 * a - 2 * w + 1) + (-7 * a - 2 * w + 1) + (-7 * a - 2 * w + 1) + (14 * a / 3) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
        show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 1 = (-7 * a - 2 * w + 1) by rfl,
        show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 2 = (-7 * a - 2 * w + 1) by rfl,
        show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 3 = (14 * a / 3) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr33D0, hr33D1, hr33D2, hr33D3])
  rw [Fin.sum_univ_four] at r33
  simp only [windowMass,
    show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 0 = (-7 * a - 2 * w + 1) by rfl,
    show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 1 = (-7 * a - 2 * w + 1) by rfl,
    show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 2 = (-7 * a - 2 * w + 1) by rfl,
    show (![(-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (-7 * a - 2 * w + 1), (14 * a / 3)] : Fin 4 → ℝ) 3 = (14 * a / 3) by rfl] at r33
  rw [show (-7 * a - 2 * w + 1) - a = (-8 * a - 2 * w + 1) by ring,
    show (14 * a / 3) - a = (11 * a / 3) by ring] at r33
  have hr34D0 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr34D1 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr34D2 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r34 := rows.denseThree hD ![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-6 * a - 2 * w + 1) + (3 * a + w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-6 * a - 2 * w + 1) by rfl,
        show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr34D0, hr34D1, hr34D2])
  rw [Fin.sum_univ_three] at r34
  simp only [windowMass,
    show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-6 * a - 2 * w + 1) by rfl,
    show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(-6 * a - 2 * w + 1), (3 * a + w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r34
  rw [show (-6 * a - 2 * w + 1) - a = (-7 * a - 2 * w + 1) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r34
  have hr35D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr35D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr35D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr35D3 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r35 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr35D0, hr35D1, hr35D2, hr35D3])
  rw [Fin.sum_univ_four] at r35
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r35
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r35
  have hr36D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr36D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr36D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r36 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + 2 * w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr36D0, hr36D1, hr36D2])
  rw [Fin.sum_univ_three] at r36
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r36
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r36
  have hr37D0 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr37D1 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr37D2 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr37D3 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r37 := rows.denseThree hD ![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-6 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr37D0, hr37D1, hr37D2, hr37D3])
  rw [Fin.sum_univ_four] at r37
  simp only [windowMass,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-6 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r37
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r37
  have hr38D0 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr38D1 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr38D2 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r38 := rows.denseThree hD ![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (2 * a + 2 * w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr38D0, hr38D1, hr38D2])
  rw [Fin.sum_univ_three] at r38
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] at r38
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r38
  have hr39D0 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr39D1 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr39D2 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr39D3 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (29 * a / 3 + 3 * w - 37 / 42) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r39 := rows.denseThree hD ![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (-7 * a / 3 + 37 / 84) + (-7 * a / 3 + 37 / 84) + (29 * a / 3 + 3 * w - 37 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (29 * a / 3 + 3 * w - 37 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr39D0, hr39D1, hr39D2, hr39D3])
  rw [Fin.sum_univ_four] at r39
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (29 * a / 3 + 3 * w - 37 / 42) by rfl] at r39
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (29 * a / 3 + 3 * w - 37 / 42) - a = (26 * a / 3 + 3 * w - 37 / 42) by ring] at r39
  have hr40D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr40D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr40D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr40D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (6 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r40 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-4 * a / 3 + 37 / 84) + (-4 * a / 3 + 37 / 84) + (6 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr40D0, hr40D1, hr40D2, hr40D3])
  rw [Fin.sum_univ_four] at r40
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (6 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (6 * a - 9 / 28) by rfl] at r40
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (6 * a - 9 / 28) - a = (5 * a - 9 / 28) by ring] at r40
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (48469 / 34993 : ℝ) * r0 +
      (48469 / 34993 : ℝ) * r1 +
      (49118 / 104979 : ℝ) * r2 +
      (96289 / 104979 : ℝ) * r3 +
      (49118 / 104979 : ℝ) * r4 +
      (1366 / 4999 : ℝ) * r5 +
      (20432 / 104979 : ℝ) * r6 +
      (13476 / 34993 : ℝ) * r7 +
      (13476 / 34993 : ℝ) * r8 +
      (13476 / 34993 : ℝ) * r9 +
      (1211 / 4999 : ℝ) * r10 +
      (1211 / 4999 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 / 7 : ℝ) * r17 +
      (1 / 7 : ℝ) * r18 +
      (1366 / 4999 : ℝ) * r19 +
      (1366 / 14997 : ℝ) * r20 +
      (21517 / 34993 : ℝ) * r21 +
      (48469 / 34993 : ℝ) * r22 +
      (55861 / 104979 : ℝ) * r23 +
      (2 / 7 : ℝ) * r24 +
      (1366 / 14997 : ℝ) * r25 +
      (25867 / 104979 : ℝ) * r26 +
      (20432 / 104979 : ℝ) * r27 +
      (30866 / 104979 : ℝ) * r28 +
      (48469 / 34993 : ℝ) * r29 +
      (21517 / 34993 : ℝ) * r30 +
      (-1 : ℝ) * r31 +
      (1 : ℝ) * r32 +
      (1366 / 14997 : ℝ) * r33 +
      (1366 / 4999 : ℝ) * r34 +
      (1521 / 34993 : ℝ) * r35 +
      (11955 / 34993 : ℝ) * r36 +
      (1211 / 4999 : ℝ) * r37 +
      (3478 / 34993 : ℝ) * r38 +
      (20432 / 104979 : ℝ) * r39 +
      (1 / 7 : ℝ) * r40
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (43778242 * a / 92163 - 419425 * p / 991 + 3817886 * w / 30721 - 8908921 / 184326) +
      (840832 / 991) * max 0 (-7 * a / 12 + 37 / 672) +
      (420416 / 991) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (17 * a / 12) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := hL (19 * a / 12) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r8
  have r9 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (7 * a / 6)) = (-7 * a / 12 + 37 / 672) by ring] at r9
  have r10 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r10
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r10
  have r11 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r11
  have r12 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r15 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r15
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (420416 / 991 : ℝ) * r0 +
      (420416 / 991 : ℝ) * r1 +
      (420416 / 991 : ℝ) * r2 +
      (420416 / 991 : ℝ) * r3 +
      (420416 / 991 : ℝ) * r4 +
      (420416 / 991 : ℝ) * r5 +
      (420416 / 991 : ℝ) * r6 +
      (2862107 / 30721 : ℝ) * r7 +
      (420416 / 991 : ℝ) * r8 +
      (420416 / 991 : ℝ) * r9 +
      (420416 / 991 : ℝ) * r10 +
      (420416 / 991 : ℝ) * r11 +
      (420416 / 991 : ℝ) * r12 +
      (-10170789 / 30721 : ℝ) * r13 +
      (-2831386 / 30721 : ℝ) * r14 +
      (1 : ℝ) * r15
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (14182115 * a / 95136 - 419425 * p / 991 + 3161685 * w / 31712 - 199165067 / 12431104) +
      (25430567 / 55496) * max 0 (-7 * a / 12 + 37 / 672) +
      (420416 / 991) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.lip (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := rows.purity (3 * a / 2) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := rows.purity (-a + 6 / 25) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (19 * a / 12) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (7 * a / 6)) = (-7 * a / 12 + 37 / 672) by ring] at r12
  have r13 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r13
  have r14 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r14
  have r15 := clipped_slope rows.monotone rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (4 * a / 3)) = (-7 * a / 12 + 37 / 672) by ring] at r15
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r19
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (420416 / 991 : ℝ) * r0 +
      (420416 / 991 : ℝ) * r1 +
      (1887271 / 55496 : ℝ) * r2 +
      (21656025 / 55496 : ℝ) * r3 +
      (1887271 / 55496 : ℝ) * r4 +
      (1887271 / 55496 : ℝ) * r5 +
      (1887271 / 55496 : ℝ) * r6 +
      (420416 / 991 : ℝ) * r7 +
      (420416 / 991 : ℝ) * r8 +
      (420416 / 991 : ℝ) * r9 +
      (420416 / 991 : ℝ) * r10 +
      (420416 / 991 : ℝ) * r11 +
      (420416 / 991 : ℝ) * r12 +
      (21656025 / 55496 : ℝ) * r13 +
      (420416 / 991 : ℝ) * r14 +
      (1887271 / 55496 : ℝ) * r15 +
      (420416 / 991 : ℝ) * r16 +
      (-420416 / 991 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (1 : ℝ) * r19
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (27935507296 * a / 67895499 - 9634780135 * p / 22631833 + 2886307415 * w / 22631833 - 80866145099 / 1901073972) +
      (19314823936 / 22631833) * max 0 (-7 * a / 12 + 37 / 672) +
      (4051676928 / 22631833) * max 0 (-55 * a / 96 - w / 4 + 47 / 672) +
      (9657411968 / 22631833) * max 0 (-41 * a / 32 + 27 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (4 * a / 3) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-10 * a / 3 + 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (3 * a / 2) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := rows.purity (-a + 6 / 25) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (19 * a / 12) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := clipped_slope rows.monotone rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (a)) = (-7 * a / 12 + 37 / 672) by ring] at r12
  have r13 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r13
  have r14 := clipped_slope rows.monotone rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-8 * a - 2 * w + 1) - (-41 * a / 12 + 37 / 84)) = (-55 * a / 96 - w / 4 + 47 / 672) by ring] at r14
  have r15 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r15
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r15
  have r16 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r16
  have r17 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r20 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r20
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (9657411968 / 22631833 : ℝ) * r0 +
      (9657411968 / 22631833 : ℝ) * r1 +
      (4051676928 / 22631833 : ℝ) * r2 +
      (5605735040 / 22631833 : ℝ) * r3 +
      (4051676928 / 22631833 : ℝ) * r4 +
      (4051676928 / 22631833 : ℝ) * r5 +
      (5605735040 / 22631833 : ℝ) * r6 +
      (9657411968 / 22631833 : ℝ) * r7 +
      (9657411968 / 22631833 : ℝ) * r8 +
      (9657411968 / 22631833 : ℝ) * r9 +
      (9657411968 / 22631833 : ℝ) * r10 +
      (4669254091 / 22631833 : ℝ) * r11 +
      (9657411968 / 22631833 : ℝ) * r12 +
      (9657411968 / 22631833 : ℝ) * r13 +
      (4051676928 / 22631833 : ℝ) * r14 +
      (5605735040 / 22631833 : ℝ) * r15 +
      (9657411968 / 22631833 : ℝ) * r16 +
      (9657411968 / 22631833 : ℝ) * r17 +
      (-4988157877 / 22631833 : ℝ) * r18 +
      (-4646622258 / 22631833 : ℝ) * r19 +
      (1 : ℝ) * r20
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (3201641641 * a / 5921172 - 1469618615 * p / 3454017 + 530556991 * w / 3947448 - 128055907981 / 2321099424) +
      (863919592 / 1151339) * max 0 (-7 * a / 12 + 37 / 672) +
      (559343072 / 3454017) * max 0 (-55 * a / 96 - w / 4 + 47 / 672) +
      (1473072632 / 3454017) * max 0 (-41 * a / 32 + 27 / 224) +
      (304576520 / 1151339) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (4 * a / 3) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (19 * a / 12) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r10
  have r11 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (7 * a / 6)) = (-7 * a / 12 + 37 / 672) by ring] at r11
  have r12 := clipped_slope rows.monotone rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-8 * a - 2 * w + 1) - (-41 * a / 12 + 37 / 84)) = (-55 * a / 96 - w / 4 + 47 / 672) by ring] at r12
  have r13 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r13
  have r14 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r14
  have r15 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r15
  have r16 := clipped_slope rows.monotone rows.purity (5 * a / 4) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-41 * a / 12 + 37 / 84) - (5 * a / 4)) = (-7 * a / 12 + 37 / 672) by ring] at r16
  have r17 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r20 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r20
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1473072632 / 3454017 : ℝ) * r0 +
      (1473072632 / 3454017 : ℝ) * r1 +
      (304576520 / 1151339 : ℝ) * r2 +
      (559343072 / 3454017 : ℝ) * r3 +
      (559343072 / 3454017 : ℝ) * r4 +
      (304576520 / 1151339 : ℝ) * r5 +
      (559343072 / 3454017 : ℝ) * r6 +
      (1473072632 / 3454017 : ℝ) * r7 +
      (1473072632 / 3454017 : ℝ) * r8 +
      (1473072632 / 3454017 : ℝ) * r9 +
      (1473072632 / 3454017 : ℝ) * r10 +
      (559343072 / 3454017 : ℝ) * r11 +
      (559343072 / 3454017 : ℝ) * r12 +
      (304576520 / 1151339 : ℝ) * r13 +
      (1473072632 / 3454017 : ℝ) * r14 +
      (304576520 / 1151339 : ℝ) * r15 +
      (559343072 / 3454017 : ℝ) * r16 +
      (1473072632 / 3454017 : ℝ) * r17 +
      (-1473072632 / 3454017 : ℝ) * r18 +
      (1 : ℝ) * r19 +
      (1 : ℝ) * r20
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000) (gates : O2LeftGates 4 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (7127487259 * a / 21392082 - 506688940 * p / 1188449 + 101337788 * w / 1188449 - 8648390083 / 266212576) +
      (507877389 / 1188449) * max 0 (-7 * a / 12 + 37 / 672) +
      (266437652 / 3565347) * max 0 (41 * a / 12 - 9 / 28) +
      (4659656492 / 10696041) * max 0 (-41 * a / 32 + 27 / 224) +
      (710552965 / 10696041) * max 0 (-3 * a / 4 + 9 * w / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (17 * a / 12) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := hL (19 * a / 12) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := hL (-9 * a + 1) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (7 * a / 6)) = (-7 * a / 12 + 37 / 672) by ring] at r10
  have r11 := rows.clipped (19 * a / 12) (5 * a - 9 / 28)
  rw [show (5 * a - 9 / 28) - (19 * a / 12) = (41 * a / 12 - 9 / 28) by ring] at r11
  have r12 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((19 * a / 12) - (5 * a - 9 / 28)) = (-41 * a / 32 + 27 / 224) by ring] at r12
  have r13 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((-9 * a + 1) - (-7 * a - 3 * w + 1)) = (-3 * a / 4 + 9 * w / 8) by ring] at r13
  have r14 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r15 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r16
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (507877389 / 1188449 : ℝ) * r0 +
      (507877389 / 1188449 : ℝ) * r1 +
      (507877389 / 1188449 : ℝ) * r2 +
      (507877389 / 1188449 : ℝ) * r3 +
      (507877389 / 1188449 : ℝ) * r4 +
      (507877389 / 1188449 : ℝ) * r5 +
      (3860343536 / 10696041 : ℝ) * r6 +
      (710552965 / 10696041 : ℝ) * r7 +
      (710552965 / 10696041 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (507877389 / 1188449 : ℝ) * r10 +
      (266437652 / 3565347 : ℝ) * r11 +
      (4659656492 / 10696041 : ℝ) * r12 +
      (710552965 / 10696041 : ℝ) * r13 +
      (507877389 / 1188449 : ℝ) * r14 +
      (-506688940 / 1188449 : ℝ) * r15 +
      (1 : ℝ) * r16
  exact hbound.trans hcost

theorem o2_left_four_cell_5 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 4 a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 189 / 2000)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    : P (37 / 84) ≤ 3 / 28 := by
  rcases hsplit (2 * a) with hLthree0 | hDthree0
  · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
    · rcases hsplit (6 / 25) with hLthree2 | hDthree2
      · rcases hsplit (3 * a) with hLthree3 | hDthree3
        · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
          · exact left_four_leaf_6 rows hlo hhi gates hLthree4
          · exact left_four_leaf_5 rows hlo hhi gates hLthree3 hDthree4
        · exact left_four_leaf_4 rows hlo hhi gates hLthree2 hDthree3
      · exact left_four_leaf_3 rows hlo hhi gates hLthree1 hDthree2
    · exact left_four_leaf_2 rows hlo hhi gates hLthree0 hDthree1
  · exact left_four_leaf_1 rows hlo hhi gates hDthree0

end Erdos361.Row6
