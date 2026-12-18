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
private theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-4150851 * a / 1329640 - 48877 * p / 33241 - 12633 * w / 66482 + 30631 / 71596) +
      (14068 / 166205) * max 0 (-55 * a / 12 - 2 * w + 47 / 84) +
      (64863 / 166205) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (50547 / 166205) * max 0 (-41 * a / 12 + 9 / 28) +
      (14068 / 166205) * max 0 (-41 * a / 96 + 9 / 224) +
      (14068 / 166205) * max 0 (41 * a / 12 - 9 / 28)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (5 * a / 4) (26 * a / 3 + 3 * w - 37 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-6 * a - 5 * w + 1) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := rows.purity (17 * a / 12) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.lip (5 * a - 9 / 28) (-3 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.lip (-3 * a - 2 * w + 47 / 84) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 : P (-35 * a / 12 + 37 / 84) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 : P (11 * a / 6) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r15 : P (-11 * a / 4 + 37 / 84) ≤ P (-8 * a - w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 : P (-8 * a - w + 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.lip (-2 * a - 2 * w + 47 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 : P (7 * a - 9 / 28) ≤ P (-5 * a - 3 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 := rows.lip (-6 * a + 1) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r20 := rows.lip (-4 * a - 3 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r22 := clipped_slope rows.monotone rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (a)) = (-7 * a / 12 + 37 / 672) by ring] at r22
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r22
  have r23 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r23
  have r24 := rows.clipped (7 * a / 4) (a + w)
  rw [show (a + w) - (7 * a / 4) = (-3 * a / 4 + w) by ring] at r24
  rw [max_eq_left (show (-3 * a / 4 + w) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r24
  have r25 := rows.clipped (-35 * a / 12 + 37 / 84) (7 * a / 4)
  rw [show (7 * a / 4) - (-35 * a / 12 + 37 / 84) = (14 * a / 3 - 37 / 84) by ring] at r25
  rw [max_eq_left (show (14 * a / 3 - 37 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r25
  have r26 := rows.clipped (-29 * a / 12 + 37 / 84) (-7 * a - 2 * w + 1)
  rw [show (-7 * a - 2 * w + 1) - (-29 * a / 12 + 37 / 84) = (-55 * a / 12 - 2 * w + 47 / 84) by ring] at r26
  have r27 := rows.clipped (-7 * a / 3 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-7 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r27
  have r28 := rows.clipped (-4 * a / 3 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-4 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r28
  have r29 := rows.clipped (7 * a - 9 / 28) (43 * a / 12)
  rw [show (43 * a / 12) - (7 * a - 9 / 28) = (-41 * a / 12 + 9 / 28) by ring] at r29
  have r30 := clipped_slope rows.monotone rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-41 * a / 12 + 37 / 84) - (5 / 42)) = (-41 * a / 96 + 9 / 224) by ring] at r30
  have r31 := clipped_slope rows.monotone rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (4 * a / 3)) = (-7 * a / 12 + 37 / 672) by ring] at r31
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r31
  have r32 := rows.clipped (5 * a - 9 / 28) (19 * a / 12)
  rw [show (19 * a / 12) - (5 * a - 9 / 28) = (-41 * a / 12 + 9 / 28) by ring] at r32
  have r33 := rows.clipped (31 * a / 12) (6 * a - 9 / 28)
  rw [show (6 * a - 9 / 28) - (31 * a / 12) = (41 * a / 12 - 9 / 28) by ring] at r33
  have r34 := rows.clipped (-6 * a - 2 * w + 1) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-6 * a - 2 * w + 1) = (8 * a + 4 * w - 1) by ring] at r34
  rw [max_eq_right (show 0 ≤ (8 * a + 4 * w - 1) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r34
  have r35 := rows.clipped (29 * a / 3 + 3 * w - 37 / 42) (a + 2 * w)
  rw [show (a + 2 * w) - (29 * a / 3 + 3 * w - 37 / 42) = (-26 * a / 3 - w + 37 / 42) by ring] at r35
  rw [max_eq_right (show 0 ≤ (-26 * a / 3 - w + 37 / 42) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r35
  have r36 := rows.clipped (55 * a / 12) (-6 * a + 1)
  rw [show (-6 * a + 1) - (55 * a / 12) = (-127 * a / 12 + 1) by ring] at r36
  rw [max_eq_right (show 0 ≤ (-127 * a / 12 + 1) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r36
  have r37 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r38 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r39 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r40 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r41 := rows.growthTwo
  have hr42D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r42 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + w) + (2 * a + w) + (2 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + w), (2 * a + w), (2 * a + w)] : Fin 4 → ℝ) 3 = (2 * a + w) by rfl] at r42
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + w) - a = (a + w) by ring] at r42
  have hr43D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr43D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr43D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r43 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (4 * a + w) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr43D0, hr43D1, hr43D2])
  rw [Fin.sum_univ_three] at r43
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (4 * a + w) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (4 * a + w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r43
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r43
  have hr44D0 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr44D1 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr44D2 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr44D3 : (if (2 * a) ≤ (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r44 := rows.denseThree hD ![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-6 * a - 3 * w + 1) + (-2 * a + 37 / 84) + (-a + 37 / 84) + (31 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
        show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
        show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 3 = (31 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr44D0, hr44D1, hr44D2, hr44D3])
  rw [Fin.sum_univ_four] at r44
  simp only [windowMass,
    show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 0 = (-6 * a - 3 * w + 1) by rfl,
    show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 2 = (-a + 37 / 84) by rfl,
    show (![(-6 * a - 3 * w + 1), (-2 * a + 37 / 84), (-a + 37 / 84), (31 * a / 12)] : Fin 4 → ℝ) 3 = (31 * a / 12) by rfl] at r44
  rw [show (-6 * a - 3 * w + 1) - a = (-7 * a - 3 * w + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring] at r44
  have hr45D0 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-6 * a - 2 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr45D1 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr45D2 : (if (2 * a) ≤ (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r45 := rows.denseThree hD ![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-6 * a - 2 * w + 1) + (37 / 84) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-6 * a - 2 * w + 1) by rfl,
        show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr45D0, hr45D1, hr45D2])
  rw [Fin.sum_univ_three] at r45
  simp only [windowMass,
    show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-6 * a - 2 * w + 1) by rfl,
    show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-6 * a - 2 * w + 1), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] at r45
  rw [show (-6 * a - 2 * w + 1) - a = (-7 * a - 2 * w + 1) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r45
  have hr46D0 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr46D1 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-29 * a / 12 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr46D2 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r46 := rows.denseThree hD ![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (-29 * a / 12 + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-29 * a / 12 + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr46D0, hr46D1, hr46D2])
  rw [Fin.sum_univ_three] at r46
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-29 * a / 12 + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-29 * a / 12 + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r46
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (-29 * a / 12 + 37 / 84) - a = (-41 * a / 12 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r46
  have hr47D0 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-5 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr47D1 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr47D2 : (if (2 * a) ≤ (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r47 := rows.denseThree hD ![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-5 * a - 3 * w + 1) + (2 * a + 2 * w) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr47D0, hr47D1, hr47D2])
  rw [Fin.sum_univ_three] at r47
  simp only [windowMass,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 0 = (-5 * a - 3 * w + 1) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-5 * a - 3 * w + 1), (2 * a + 2 * w), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r47
  rw [show (-5 * a - 3 * w + 1) - a = (-6 * a - 3 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r47
  have hr48D0 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr48D1 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr48D2 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r48 := rows.denseThree hD ![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (2 * a + 2 * w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr48D0, hr48D1, hr48D2])
  rw [Fin.sum_univ_three] at r48
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-4 * a - 3 * w + 1), (2 * a + 2 * w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] at r48
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r48
  have hr49D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a - 2 * w + 47 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr49D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr49D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r49 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a - 2 * w + 47 / 84) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a - 2 * w + 47 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr49D1, hr49D2, hr49D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r49
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a - 2 * w + 47 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r49
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a - 2 * w + 47 / 84) - a = (-3 * a - 2 * w + 47 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r49
  have hr50D0 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a - 3 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr50D1 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr50D2 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr50D3 : (if (2 * a) ≤ (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (29 * a / 3 + 3 * w - 37 / 42) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r50 := rows.denseThree hD ![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a - 3 * w + 1) + (-7 * a / 3 + 37 / 84) + (-7 * a / 3 + 37 / 84) + (29 * a / 3 + 3 * w - 37 / 42) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (29 * a / 3 + 3 * w - 37 / 42) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr50D0, hr50D1, hr50D2, hr50D3])
  rw [Fin.sum_univ_four] at r50
  simp only [windowMass,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 0 = (-4 * a - 3 * w + 1) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 2 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a - 3 * w + 1), (-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (29 * a / 3 + 3 * w - 37 / 42)] : Fin 4 → ℝ) 3 = (29 * a / 3 + 3 * w - 37 / 42) by rfl] at r50
  rw [show (-4 * a - 3 * w + 1) - a = (-5 * a - 3 * w + 1) by ring,
    show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (29 * a / 3 + 3 * w - 37 / 42) - a = (26 * a / 3 + 3 * w - 37 / 42) by ring] at r50
  have hr51D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr51D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr51D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr51D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (7 * a - 9 / 28) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r51 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-7 * a / 3 + 37 / 84) + (-4 * a / 3 + 37 / 84) + (7 * a - 9 / 28) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr51D0, hr51D1, hr51D2, hr51D3])
  rw [Fin.sum_univ_four] at r51
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 2 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a - 9 / 28)] : Fin 4 → ℝ) 3 = (7 * a - 9 / 28) by rfl] at r51
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (7 * a - 9 / 28) - a = (6 * a - 9 / 28) by ring] at r51
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (154376 / 166205 : ℝ) * r0 +
      (154376 / 166205 : ℝ) * r1 +
      (15811 / 33241 : ℝ) * r2 +
      (75321 / 166205 : ℝ) * r3 +
      (78931 / 166205 : ℝ) * r4 +
      (124 / 166205 : ℝ) * r5 +
      (64863 / 166205 : ℝ) * r6 +
      (64863 / 166205 : ℝ) * r7 +
      (75321 / 166205 : ℝ) * r8 +
      (75321 / 166205 : ℝ) * r9 +
      (75321 / 166205 : ℝ) * r10 +
      (9437 / 33241 : ℝ) * r11 +
      (28136 / 166205 : ℝ) * r12 +
      (15811 / 33241 : ℝ) * r13 +
      (15811 / 33241 : ℝ) * r14 +
      (15811 / 33241 : ℝ) * r15 +
      (15811 / 33241 : ℝ) * r16 +
      (19049 / 166205 : ℝ) * r17 +
      (8343 / 166205 : ℝ) * r18 +
      (36479 / 166205 : ℝ) * r19 +
      (38842 / 166205 : ℝ) * r20 +
      (99227 / 166205 : ℝ) * r21 +
      (154376 / 166205 : ℝ) * r22 +
      (154376 / 166205 : ℝ) * r23 +
      (15811 / 33241 : ℝ) * r24 +
      (15811 / 33241 : ℝ) * r25 +
      (14068 / 166205 : ℝ) * r26 +
      (10159 / 33241 : ℝ) * r27 +
      (14068 / 166205 : ℝ) * r28 +
      (22411 / 166205 : ℝ) * r29 +
      (14068 / 166205 : ℝ) * r30 +
      (64863 / 166205 : ℝ) * r31 +
      (28136 / 166205 : ℝ) * r32 +
      (14068 / 166205 : ℝ) * r33 +
      (14068 / 166205 : ℝ) * r34 +
      (124 / 166205 : ℝ) * r35 +
      (36479 / 166205 : ℝ) * r36 +
      (19049 / 166205 : ℝ) * r37 +
      (154376 / 166205 : ℝ) * r38 +
      (-16307 / 166205 : ℝ) * r39 +
      (699 / 12785 : ℝ) * r40 +
      (15811 / 33241 : ℝ) * r41 +
      (20916 / 166205 : ℝ) * r42 +
      (36479 / 166205 : ℝ) * r43 +
      (28136 / 166205 : ℝ) * r44 +
      (14068 / 166205 : ℝ) * r45 +
      (14068 / 166205 : ℝ) * r46 +
      (26269 / 166205 : ℝ) * r47 +
      (4930 / 33241 : ℝ) * r48 +
      (19049 / 166205 : ℝ) * r49 +
      (124 / 166205 : ℝ) * r50 +
      (14068 / 166205 : ℝ) * r51
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (-7 * a / 2 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := hL (5 * a - 9 / 28) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r7
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r7
  have r8 := clipped_slope rows.monotone rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-7 * a / 2 + 37 / 84) - (7 * a / 6)) = (-7 * a / 12 + 37 / 672) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r8
  have r9 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r12
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (16800 / 23 : ℝ) * r0 +
      (16800 / 23 : ℝ) * r1 +
      (16800 / 23 : ℝ) * r2 +
      (16800 / 23 : ℝ) * r3 +
      (16800 / 23 : ℝ) * r4 +
      (16800 / 23 : ℝ) * r5 +
      (16800 / 23 : ℝ) * r6 +
      (16800 / 23 : ℝ) * r7 +
      (16800 / 23 : ℝ) * r8 +
      (16800 / 23 : ℝ) * r9 +
      (-16800 / 23 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (1 : ℝ) * r12
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-83977 * a / 46 - 16777 * p / 23 + w / 8 + 924207 / 5152)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-a + 6 / 25) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r9
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r12
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (16800 / 23 : ℝ) * r0 +
      (16800 / 23 : ℝ) * r1 +
      (16800 / 23 : ℝ) * r2 +
      (16800 / 23 : ℝ) * r3 +
      (16800 / 23 : ℝ) * r4 +
      (16800 / 23 : ℝ) * r5 +
      (16800 / 23 : ℝ) * r6 +
      (16800 / 23 : ℝ) * r7 +
      (16800 / 23 : ℝ) * r8 +
      (16800 / 23 : ℝ) * r9 +
      (16800 / 23 : ℝ) * r10 +
      (-16777 / 23 : ℝ) * r11 +
      (1 : ℝ) * r12
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-83977 * a / 46 - 16777 * p / 23 + w / 8 + 924207 / 5152)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-a + 6 / 25) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r9
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r12
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (16800 / 23 : ℝ) * r0 +
      (16800 / 23 : ℝ) * r1 +
      (16800 / 23 : ℝ) * r2 +
      (16800 / 23 : ℝ) * r3 +
      (16800 / 23 : ℝ) * r4 +
      (16800 / 23 : ℝ) * r5 +
      (16800 / 23 : ℝ) * r6 +
      (16800 / 23 : ℝ) * r7 +
      (16800 / 23 : ℝ) * r8 +
      (16800 / 23 : ℝ) * r9 +
      (16800 / 23 : ℝ) * r10 +
      (-16777 / 23 : ℝ) * r11 +
      (1 : ℝ) * r12
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (2 * w) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := hL (5 * a - 9 / 28) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r7
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r7
  have r8 := clipped_slope rows.monotone rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (17 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r8
  have r9 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((2 * w) - (-6 * a - 5 * w + 1)) = (3 * a / 4 + 7 * w / 8 - 1 / 8) by ring] at r9
  rw [max_eq_right (show 0 ≤ (3 * a / 4 + 7 * w / 8 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (16800 / 23 : ℝ) * r0 +
      (16800 / 23 : ℝ) * r1 +
      (16800 / 23 : ℝ) * r2 +
      (16800 / 23 : ℝ) * r3 +
      (16800 / 23 : ℝ) * r4 +
      (16800 / 23 : ℝ) * r5 +
      (16800 / 23 : ℝ) * r6 +
      (16800 / 23 : ℝ) * r7 +
      (16800 / 23 : ℝ) * r8 +
      (16800 / 23 : ℝ) * r9 +
      (16800 / 23 : ℝ) * r10 +
      (-16800 / 23 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-33577 * a / 46 - 16777 * p / 23 + 50423 * w / 184 + 302607 / 5152)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (7 * a / 6) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (2 * w) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := hL (5 * a - 9 / 28) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := clipped_slope rows.monotone rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (13 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r7
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r7
  have r8 := clipped_slope rows.monotone rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (17 * a / 12)) = (-7 * a / 12 + 37 / 672) by ring] at r8
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r8
  have r9 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((2 * w) - (-6 * a - 5 * w + 1)) = (3 * a / 4 + 7 * w / 8 - 1 / 8) by ring] at r9
  rw [max_eq_right (show 0 ≤ (3 * a / 4 + 7 * w / 8 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r9
  have r10 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r13
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (16800 / 23 : ℝ) * r0 +
      (16800 / 23 : ℝ) * r1 +
      (16800 / 23 : ℝ) * r2 +
      (16800 / 23 : ℝ) * r3 +
      (16800 / 23 : ℝ) * r4 +
      (16800 / 23 : ℝ) * r5 +
      (16800 / 23 : ℝ) * r6 +
      (16800 / 23 : ℝ) * r7 +
      (16800 / 23 : ℝ) * r8 +
      (16800 / 23 : ℝ) * r9 +
      (16800 / 23 : ℝ) * r10 +
      (-16800 / 23 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13
  exact hbound.trans hcost

theorem o2_left_five_cell_4 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 47 / 500 ≤ a) (hhi : a ≤ 77 / 816)
    (hsplit : ∀ L : ℝ, T7.SlopeUpTo P (3 / 8) L ∨ T7.DenseBelow P (3 / 8) L)
    (_hsplit4 : ∀ L : ℝ, T7.SlopeUpTo P (5 / 18) L ∨ T7.DenseBelow P (5 / 18) L)
    : P (37 / 84) ≤ 3 / 28 := by
  rcases hsplit (2 * a) with hLthree0 | hDthree0
  · rcases hsplit (2 * a + w / 2) with hLthree1 | hDthree1
    · rcases hsplit (6 / 25) with hLthree2 | hDthree2
      · rcases hsplit (3 * a) with hLthree3 | hDthree3
        · rcases hsplit (2 * a + 2 * w) with hLthree4 | hDthree4
          · exact left_five_leaf_6 rows hlo hhi gates hLthree4
          · exact left_five_leaf_5 rows hlo hhi gates hLthree3 hDthree4
        · exact left_five_leaf_4 rows hlo hhi gates hLthree2 hDthree3
      · exact left_five_leaf_3 rows hlo hhi gates hLthree1 hDthree2
    · exact left_five_leaf_2 rows hlo hhi gates hLthree0 hDthree1
  · exact left_five_leaf_1 rows hlo hhi gates hDthree0

end Erdos361.Row6
