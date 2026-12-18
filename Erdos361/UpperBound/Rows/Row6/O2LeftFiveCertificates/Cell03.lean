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
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-2481315 * a / 2314384 - 311738 * p / 433947 - 187489 * w / 433947 + 35305625 / 145806192) +
      (6120 / 144649) * max 0 (55 * a / 12 + 2 * w - 47 / 84) +
      (1 / 3) * max 0 (10 * a / 3 + 2 * w - 37 / 84)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r15 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.lip (5 * a - 9 / 28) (-3 * a - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r19 : P (-35 * a / 12 + 37 / 84) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r20 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r21 : P (-17 * a / 6 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r22 : P (23 * a / 12) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r23 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r24 := rows.lip (-13 * a / 6 + 37 / 84) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r25 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r26 := rows.lip (-7 * a / 6 + 37 / 84) (43 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r27 := rows.lip (3 * a + w) (-a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r28 := rows.lip (55 * a / 12) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r29 := rows.lip (-a / 12 + 37 / 84) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r30 := rows.lip (14 * a / 3) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r31 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r31
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r31
  have r32 := rows.clipped (-2 * a - 2 * w + 47 / 84) (31 * a / 12)
  rw [show (31 * a / 12) - (-2 * a - 2 * w + 47 / 84) = (55 * a / 12 + 2 * w - 47 / 84) by ring] at r32
  have r33 := rows.clipped (-4 * a / 3 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-4 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r33
  have r34 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r35 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r36 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r37 := rows.growthTwo
  have hr38D0 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr38D1 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr38D2 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r38 := rows.denseThree hD ![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a / 3 + 37 / 84) + (-a + 37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr38D0, hr38D1, hr38D2])
  rw [Fin.sum_univ_three] at r38
  simp only [windowMass,
    show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r38
  rw [show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r38
  have hr39D0 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr39D1 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr39D2 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r39 := rows.denseThree hD ![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-4 * a / 3 + 37 / 84) + (37 / 84) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr39D0, hr39D1, hr39D2])
  rw [Fin.sum_univ_three] at r39
  simp only [windowMass,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] at r39
  rw [show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r39
  have hr40D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr40D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr40D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r40 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr40D0, hr40D1, hr40D2])
  rw [Fin.sum_univ_three] at r40
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r40
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r40
  have hr41D0 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr41D1 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr41D2 : (if (2 * a) ≤ (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r41 := rows.denseThree hD ![(3 * a + w), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (3 * a + w) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_three,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
        show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr41D0, hr41D1, hr41D2])
  rw [Fin.sum_univ_three] at r41
  simp only [windowMass,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 0 = (3 * a + w) by rfl,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 1 = (3 * a + w) by rfl,
    show (![(3 * a + w), (3 * a + w), (3 * a + w)] : Fin 3 → ℝ) 2 = (3 * a + w) by rfl] at r41
  rw [show (3 * a + w) - a = (2 * a + w) by ring] at r41
  have hr42D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r42 := rows.denseThree hD ![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-7 * a / 6 + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 3 = (-7 * a / 6 + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-7 * a / 6 + 37 / 84)] : Fin 4 → ℝ) 3 = (-7 * a / 6 + 37 / 84) by rfl] at r42
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-7 * a / 6 + 37 / 84) - a = (-13 * a / 6 + 37 / 84) by ring] at r42
  have hr43D0 : (if (2 * a) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-13 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr43D1 : (if (2 * a) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr43D2 : (if (2 * a) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr43D3 : (if (2 * a) ≤ (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r43 := rows.denseThree hD ![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-13 * a / 6 + 37 / 84) + (-2 * a + 37 / 84) + (-2 * a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
        show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr43D0, hr43D1, hr43D2, hr43D3])
  rw [Fin.sum_univ_four] at r43
  simp only [windowMass,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-13 * a / 6 + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-2 * a + 37 / 84) by rfl,
    show (![(-13 * a / 6 + 37 / 84), (-2 * a + 37 / 84), (-2 * a + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r43
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r43
  have hr44D1 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a - 2 * w + 47 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr44D2 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have hr44D3 : (if (2 * a) ≤ (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    exact ite_eq_left h
  have r44 := rows.denseThree hD ![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
    (by
      have hbudget : (-3 * a + 37 / 84) + (-2 * a - 2 * w + 47 / 84) + (3 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
      simpa only [Fin.sum_univ_four,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a - 2 * w + 47 / 84) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
        show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr44D1, hr44D2, hr44D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r44
  simp only [windowMass,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-3 * a + 37 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (-2 * a - 2 * w + 47 / 84) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (3 * a + w) by rfl,
    show (![(-3 * a + 37 / 84), (-2 * a - 2 * w + 47 / 84), (3 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r44
  rw [show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-2 * a - 2 * w + 47 / 84) - a = (-3 * a - 2 * w + 47 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r44
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (293378 / 433947 : ℝ) * r0 +
      (293378 / 433947 : ℝ) * r1 +
      (293378 / 433947 : ℝ) * r2 +
      (5023297 / 20829456 : ℝ) * r3 +
      (9058847 / 20829456 : ℝ) * r4 +
      (5023297 / 20829456 : ℝ) * r5 +
      (5023297 / 20829456 : ℝ) * r6 +
      (5023297 / 20829456 : ℝ) * r7 +
      (5023297 / 20829456 : ℝ) * r8 +
      (5023297 / 20829456 : ℝ) * r9 +
      (5023297 / 20829456 : ℝ) * r10 +
      (148729 / 433947 : ℝ) * r11 +
      (148729 / 433947 : ℝ) * r12 +
      (148729 / 433947 : ℝ) * r13 +
      (148729 / 433947 : ℝ) * r14 +
      (6120 / 144649 : ℝ) * r15 +
      (6120 / 144649 : ℝ) * r16 +
      (1 / 3 : ℝ) * r17 +
      (1 / 3 : ℝ) * r18 +
      (1 / 3 : ℝ) * r19 +
      (1 / 3 : ℝ) * r20 +
      (1 / 3 : ℝ) * r21 +
      (1 / 3 : ℝ) * r22 +
      (1 / 3 : ℝ) * r23 +
      (122209 / 433947 : ℝ) * r24 +
      (150769 / 433947 : ℝ) * r25 +
      (2720 / 144649 : ℝ) * r26 +
      (150769 / 433947 : ℝ) * r27 +
      (148729 / 433947 : ℝ) * r28 +
      (148729 / 433947 : ℝ) * r29 +
      (148729 / 433947 : ℝ) * r30 +
      (9058847 / 20829456 : ℝ) * r31 +
      (6120 / 144649 : ℝ) * r32 +
      (1 / 3 : ℝ) * r33 +
      (6120 / 144649 : ℝ) * r34 +
      (293378 / 433947 : ℝ) * r35 +
      (122209 / 433947 : ℝ) * r36 +
      (1 / 3 : ℝ) * r37 +
      (1360 / 144649 : ℝ) * r38 +
      (140569 / 433947 : ℝ) * r39 +
      (1 / 3 : ℝ) * r40 +
      (114049 / 1301841 : ℝ) * r41 +
      (2720 / 144649 : ℝ) * r42 +
      (130369 / 433947 : ℝ) * r43 +
      (6120 / 144649 : ℝ) * r44
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-8397 * a - 8399 * p + 12599 * w / 4 + 75581 / 112) +
      (1) * max 0 (-4 * a + 3 / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := hL (-9 * a + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 := clipped_slope rows.monotone hL (5 * a / 3) (-9 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (3 / 8) * ((-9 * a + 1) - (5 * a / 3)) = (-4 * a + 3 / 8) by ring] at r14
  have r15 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r15
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r15
  have r16 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r18 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r18
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8400 : ℝ) * r0 +
      (8400 : ℝ) * r1 +
      (8400 : ℝ) * r2 +
      (8400 : ℝ) * r3 +
      (8400 : ℝ) * r4 +
      (8400 : ℝ) * r5 +
      (8400 : ℝ) * r6 +
      (8400 : ℝ) * r7 +
      (8400 : ℝ) * r8 +
      (8400 : ℝ) * r9 +
      (8400 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (8399 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (8400 : ℝ) * r15 +
      (8400 : ℝ) * r16 +
      (-8399 : ℝ) * r17 +
      (1 : ℝ) * r18
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-8401 * a - 8399 * p + 12599 * w / 4 + 75623 / 112)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r14
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r14
  have r15 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8400 : ℝ) * r0 +
      (8400 : ℝ) * r1 +
      (8400 : ℝ) * r2 +
      (8400 : ℝ) * r3 +
      (8400 : ℝ) * r4 +
      (8400 : ℝ) * r5 +
      (8400 : ℝ) * r6 +
      (8400 : ℝ) * r7 +
      (8400 : ℝ) * r8 +
      (8399 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (8399 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (8399 : ℝ) * r13 +
      (8400 : ℝ) * r14 +
      (8400 : ℝ) * r15 +
      (-8399 : ℝ) * r16 +
      (1 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-8401 * a - 8399 * p + 12599 * w / 4 + 75623 / 112)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r14 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r14
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r14
  have r15 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8400 : ℝ) * r0 +
      (8400 : ℝ) * r1 +
      (8400 : ℝ) * r2 +
      (8400 : ℝ) * r3 +
      (8400 : ℝ) * r4 +
      (8400 : ℝ) * r5 +
      (8400 : ℝ) * r6 +
      (8400 : ℝ) * r7 +
      (8400 : ℝ) * r8 +
      (8399 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (8399 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (8399 : ℝ) * r13 +
      (8400 : ℝ) * r14 +
      (8400 : ℝ) * r15 +
      (-8399 : ℝ) * r16 +
      (1 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-11901 * a - 8399 * p + 4199 * w / 4 + 127423 / 112) +
      (8400) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r13
  have r14 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r14
  have r15 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8400 : ℝ) * r0 +
      (8400 : ℝ) * r1 +
      (8400 : ℝ) * r2 +
      (8400 : ℝ) * r3 +
      (8400 : ℝ) * r4 +
      (8400 : ℝ) * r5 +
      (8400 : ℝ) * r6 +
      (8400 : ℝ) * r7 +
      (8399 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (8399 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (8399 : ℝ) * r12 +
      (8400 : ℝ) * r13 +
      (8400 : ℝ) * r14 +
      (8400 : ℝ) * r15 +
      (-8399 : ℝ) * r16 +
      (1 : ℝ) * r17
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
private theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500) (gates : O2LeftGates 5 a p w)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-11901 * a - 8399 * p + 4199 * w / 4 + 127423 / 112) +
      (8400) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r4 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r5 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r6 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r7 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r8 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r9 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r10 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r11 := hL (-7 * a - 3 * w + 1) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r12 := hL (-37 * a / 12 + 37 / 84) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r13 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r13
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]))] at r13
  have r14 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r14
  have r15 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r16 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass])
  have r17 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (8400 : ℝ) * r0 +
      (8400 : ℝ) * r1 +
      (8400 : ℝ) * r2 +
      (8400 : ℝ) * r3 +
      (8400 : ℝ) * r4 +
      (8400 : ℝ) * r5 +
      (8400 : ℝ) * r6 +
      (8400 : ℝ) * r7 +
      (8399 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (8399 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (8399 : ℝ) * r12 +
      (8400 : ℝ) * r13 +
      (8400 : ℝ) * r14 +
      (8400 : ℝ) * r15 +
      (-8399 : ℝ) * r16 +
      (1 : ℝ) * r17
  exact hbound.trans hcost

theorem o2_left_five_cell_3 (rows : O2LeftRows P a p w)
    (gates : O2LeftGates 5 a p w)
    (hlo : 187 / 2000 ≤ a) (hhi : a ≤ 47 / 500)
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
