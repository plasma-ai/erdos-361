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


namespace O2LeftFourCertificatesCell03

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-107279 * a / 48384 - 50 * p / 9 + 22131 / 57344) +
      (5 / 9) * max 0 (10 * a / 3 + 2 * w - 37 / 84) +
      (94987 / 516096) * max 0 (32 * a / 3 - 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 : P (-35 * a / 12 + 37 / 84) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 : P (-17 * a / 6 + 37 / 84) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 : P (-6 * a - 4 * w + 1) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 : P (a + 2 * w) ≤ P (29 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := rows.lip (29 * a / 12) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 : P (31 * a / 12) ≤ P (2 * a + w) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 : P (2 * a + w) ≤ P (-2 * a + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 : P (-2 * a + 37 / 84) ≤ P (17 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.lip (55 * a / 12) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.lip (-a / 12 + 37 / 84) (14 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.lip (-a / 12 + 37 / 84) (-6 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.lip (14 * a / 3) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 := rows.clipped (-4 * a / 3 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-4 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r27
  have r28 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r28
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r28
  have r29 := rows.clipped (-6 * a + 1) (14 * a / 3)
  rw [show (14 * a / 3) - (-6 * a + 1) = (32 * a / 3 - 1) by ring] at r29
  have r30 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r31 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r32 := rows.growthTwo
  have r33 := rows.pair (-7 * a / 3 + 37 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r33
  rw [show (-7 * a / 3 + 37 / 84) + (2 * a + 2 * w) - (1 + a) / 2 = (-5 * a / 6 + 2 * w - 5 / 84) by ring,
    show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    max_eq_left (show (-5 * a / 6 + 2 * w - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r33
  have r34 := rows.pair (2 * a + 2 * w) (29 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r34
  rw [show (2 * a + 2 * w) + (29 * a / 12) - (1 + a) / 2 = (47 * a / 12 + 2 * w - 1 / 2) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (29 * a / 12) - a = (17 * a / 12) by ring,
    max_eq_left (show (47 * a / 12 + 2 * w - 1 / 2) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r34
  have hr35D0 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr35D1 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr35D2 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r35 := rows.denseThree hD ![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-4 * a / 3 + 37 / 84) + (37 / 84) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr35D0, hr35D1, hr35D2])
  rw [Fin.sum_univ_three] at r35
  simp only [windowMass,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] at r35
  rw [show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r35
  have hr36D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr36D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr36D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r36 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr36D0, hr36D1, hr36D2])
  rw [Fin.sum_univ_three] at r36
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r36
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r36
  have hr37D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr37D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr37D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (29 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr37D3 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (17 * a / 6) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r37 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (29 * a / 12) + (17 * a / 6) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 3 = (17 * a / 6) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr37D0, hr37D1, hr37D2, hr37D3])
  rw [Fin.sum_univ_four] at r37
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (29 * a / 12), (17 * a / 6)] : Fin 4 → ℝ) 3 = (17 * a / 6) by rfl] at r37
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (29 * a / 12) - a = (17 * a / 12) by ring,
    show (17 * a / 6) - a = (11 * a / 6) by ring] at r37
  have hr38D0 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D1 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D2 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r38 := rows.denseThree hD ![(-4 * a / 3 + 37 / 84), (-a + 37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-4 * a / 3 + 37 / 84) + (-a + 37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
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
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (31 / 18 : ℝ) * r0 +
      (31 / 18 : ℝ) * r1 +
      (31 / 18 : ℝ) * r2 +
      (31 / 18 : ℝ) * r3 +
      (31 / 18 : ℝ) * r4 +
      (31 / 18 : ℝ) * r5 +
      (31 / 18 : ℝ) * r6 +
      (31 / 18 : ℝ) * r7 +
      (31 / 18 : ℝ) * r8 +
      (7 / 6 : ℝ) * r9 +
      (7 / 6 : ℝ) * r10 +
      (7 / 6 : ℝ) * r11 +
      (7 / 6 : ℝ) * r12 +
      (29 / 18 : ℝ) * r13 +
      (29 / 18 : ℝ) * r14 +
      (29 / 18 : ℝ) * r15 +
      (29 / 18 : ℝ) * r16 +
      (19 / 18 : ℝ) * r17 +
      (1 / 9 : ℝ) * r18 +
      (5 / 18 : ℝ) * r19 +
      (5 / 18 : ℝ) * r20 +
      (4 / 9 : ℝ) * r21 +
      (7 / 18 : ℝ) * r22 +
      (35239 / 172032 : ℝ) * r23 +
      (94987 / 516096 : ℝ) * r24 +
      (7 / 18 : ℝ) * r25 +
      (7 / 18 : ℝ) * r26 +
      (5 / 9 : ℝ) * r27 +
      (31 / 18 : ℝ) * r28 +
      (94987 / 516096 : ℝ) * r29 +
      (31 / 18 : ℝ) * r30 +
      (-13 / 18 : ℝ) * r31 +
      (29 / 18 : ℝ) * r32 +
      (1 / 3 : ℝ) * r33 +
      (13 / 18 : ℝ) * r34 +
      (7 / 18 : ℝ) * r35 +
      (2 / 9 : ℝ) * r36 +
      (4 / 9 : ℝ) * r37 +
      (1 / 6 : ℝ) * r38
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-347527267206831 * a / 358670139296 - 7371207880420 * p / 11208441853 - 44283289491785 * w / 89667534824 + 163079609382019 / 1255345487536) +
      (7382416322273 / 11208441853) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (46270200000 / 1601205979) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (46270200000 / 1601205979) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.lip (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r19
  have r20 := clipped_slope rows.monotone hL (-6 * a - 4 * w + 1) (23 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((23 * a / 12) - (-6 * a - 4 * w + 1)) = (95 * a / 32 + 3 * w / 2 - 3 / 8) by ring] at r20
  have r21 := rows.clipped (23 * a / 12) (-6 * a - 4 * w + 1)
  rw [show (-6 * a - 4 * w + 1) - (23 * a / 12) = (-95 * a / 12 - 4 * w + 1) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r22
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (7382416322273 / 11208441853 : ℝ) * r0 +
      (7382416322273 / 11208441853 : ℝ) * r1 +
      (7382416322273 / 11208441853 : ℝ) * r2 +
      (7382416322273 / 11208441853 : ℝ) * r3 +
      (7382416322273 / 11208441853 : ℝ) * r4 +
      (7382416322273 / 11208441853 : ℝ) * r5 +
      (7382416322273 / 11208441853 : ℝ) * r6 +
      (7382416322273 / 11208441853 : ℝ) * r7 +
      (7382416322273 / 11208441853 : ℝ) * r8 +
      (7382416322273 / 11208441853 : ℝ) * r9 +
      (7382416322273 / 11208441853 : ℝ) * r10 +
      (7382416322273 / 11208441853 : ℝ) * r11 +
      (7382416322273 / 11208441853 : ℝ) * r12 +
      (7382416322273 / 11208441853 : ℝ) * r13 +
      (7209314913768 / 78459092971 : ℝ) * r14 +
      (44467599342143 / 78459092971 : ℝ) * r15 +
      (7382416322273 / 11208441853 : ℝ) * r16 +
      (7382416322273 / 11208441853 : ℝ) * r17 +
      (7382416322273 / 11208441853 : ℝ) * r18 +
      (7382416322273 / 11208441853 : ℝ) * r19 +
      (46270200000 / 1601205979 : ℝ) * r20 +
      (46270200000 / 1601205979 : ℝ) * r21 +
      (7382416322273 / 11208441853 : ℝ) * r22 +
      (7382416322273 / 11208441853 : ℝ) * r23 +
      (-7382416322273 / 11208441853 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-347527267206831 * a / 358670139296 - 7371207880420 * p / 11208441853 - 44283289491785 * w / 89667534824 + 163079609382019 / 1255345487536) +
      (7382416322273 / 11208441853) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (46270200000 / 1601205979) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (46270200000 / 1601205979) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.lip (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r19
  have r20 := clipped_slope rows.monotone hL (-6 * a - 4 * w + 1) (23 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((23 * a / 12) - (-6 * a - 4 * w + 1)) = (95 * a / 32 + 3 * w / 2 - 3 / 8) by ring] at r20
  have r21 := rows.clipped (23 * a / 12) (-6 * a - 4 * w + 1)
  rw [show (-6 * a - 4 * w + 1) - (23 * a / 12) = (-95 * a / 12 - 4 * w + 1) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r22
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (7382416322273 / 11208441853 : ℝ) * r0 +
      (7382416322273 / 11208441853 : ℝ) * r1 +
      (7382416322273 / 11208441853 : ℝ) * r2 +
      (7382416322273 / 11208441853 : ℝ) * r3 +
      (7382416322273 / 11208441853 : ℝ) * r4 +
      (7382416322273 / 11208441853 : ℝ) * r5 +
      (7382416322273 / 11208441853 : ℝ) * r6 +
      (7382416322273 / 11208441853 : ℝ) * r7 +
      (7382416322273 / 11208441853 : ℝ) * r8 +
      (7382416322273 / 11208441853 : ℝ) * r9 +
      (7382416322273 / 11208441853 : ℝ) * r10 +
      (7382416322273 / 11208441853 : ℝ) * r11 +
      (7382416322273 / 11208441853 : ℝ) * r12 +
      (7382416322273 / 11208441853 : ℝ) * r13 +
      (7209314913768 / 78459092971 : ℝ) * r14 +
      (44467599342143 / 78459092971 : ℝ) * r15 +
      (7382416322273 / 11208441853 : ℝ) * r16 +
      (7382416322273 / 11208441853 : ℝ) * r17 +
      (7382416322273 / 11208441853 : ℝ) * r18 +
      (7382416322273 / 11208441853 : ℝ) * r19 +
      (46270200000 / 1601205979 : ℝ) * r20 +
      (46270200000 / 1601205979 : ℝ) * r21 +
      (7382416322273 / 11208441853 : ℝ) * r22 +
      (7382416322273 / 11208441853 : ℝ) * r23 +
      (-7382416322273 / 11208441853 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-4249572427 * a / 2709536 - 53724532 * p / 84673 - 322770557 * w / 677384 + 1749180191 / 9483376) +
      (53809205 / 84673) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (31480432 / 423365) * max 0 (95 * a / 12 + 4 * w - 1) +
      (31480432 / 423365) * max 0 (-95 * a / 32 - 3 * w / 2 + 3 / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r17
  have r18 := rows.clipped (-6 * a - 4 * w + 1) (23 * a / 12)
  rw [show (23 * a / 12) - (-6 * a - 4 * w + 1) = (95 * a / 12 + 4 * w - 1) by ring] at r18
  have r19 := clipped_slope rows.monotone hL (23 * a / 12) (-6 * a - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-6 * a - 4 * w + 1) - (23 * a / 12)) = (-95 * a / 32 - 3 * w / 2 + 3 / 8) by ring] at r19
  have r20 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r20
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r20
  have r21 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (53809205 / 84673 : ℝ) * r0 +
      (53809205 / 84673 : ℝ) * r1 +
      (53809205 / 84673 : ℝ) * r2 +
      (53809205 / 84673 : ℝ) * r3 +
      (53809205 / 84673 : ℝ) * r4 +
      (53809205 / 84673 : ℝ) * r5 +
      (53809205 / 84673 : ℝ) * r6 +
      (53809205 / 84673 : ℝ) * r7 +
      (53809205 / 84673 : ℝ) * r8 +
      (53809205 / 84673 : ℝ) * r9 +
      (53809205 / 84673 : ℝ) * r10 +
      (53809205 / 84673 : ℝ) * r11 +
      (53809205 / 84673 : ℝ) * r12 +
      (53809205 / 84673 : ℝ) * r13 +
      (53809205 / 84673 : ℝ) * r14 +
      (53809205 / 84673 : ℝ) * r15 +
      (53809205 / 84673 : ℝ) * r16 +
      (53809205 / 84673 : ℝ) * r17 +
      (31480432 / 423365 : ℝ) * r18 +
      (31480432 / 423365 : ℝ) * r19 +
      (53809205 / 84673 : ℝ) * r20 +
      (53809205 / 84673 : ℝ) * r21 +
      (-53809205 / 84673 : ℝ) * r22 +
      (1 : ℝ) * r23 +
      (1 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-2196795338890108967 * a / 1769237859279328 - 36362171034670230 * p / 55288683102479 - 291284389059079193 * w / 442309464819832 + 6168158000239659421 / 37153995044865888) +
      (36417459717772709 / 55288683102479) * max 0 (5 * a / 12 + w / 4 - 37 / 672) +
      (36417459717772709 / 55288683102479) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (1550231763080000 / 55288683102479) * max 0 (95 * a / 32 + 3 * w / 2 - 3 / 8) +
      (1550231763080000 / 55288683102479) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (2 * w) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.lip (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r18
  have r19 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r19
  have r20 := clipped_slope rows.monotone hL (-6 * a - 4 * w + 1) (23 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((23 * a / 12) - (-6 * a - 4 * w + 1)) = (95 * a / 32 + 3 * w / 2 - 3 / 8) by ring] at r20
  have r21 := rows.clipped (23 * a / 12) (-6 * a - 4 * w + 1)
  rw [show (-6 * a - 4 * w + 1) - (23 * a / 12) = (-95 * a / 12 - 4 * w + 1) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r22
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (36417459717772709 / 55288683102479 : ℝ) * r0 +
      (36417459717772709 / 55288683102479 : ℝ) * r1 +
      (36417459717772709 / 55288683102479 : ℝ) * r2 +
      (36417459717772709 / 55288683102479 : ℝ) * r3 +
      (36417459717772709 / 55288683102479 : ℝ) * r4 +
      (36417459717772709 / 55288683102479 : ℝ) * r5 +
      (36417459717772709 / 55288683102479 : ℝ) * r6 +
      (36417459717772709 / 55288683102479 : ℝ) * r7 +
      (36417459717772709 / 55288683102479 : ℝ) * r8 +
      (36417459717772709 / 55288683102479 : ℝ) * r9 +
      (36417459717772709 / 55288683102479 : ℝ) * r10 +
      (36417459717772709 / 55288683102479 : ℝ) * r11 +
      (36417459717772709 / 55288683102479 : ℝ) * r12 +
      (35659147636365250 / 387020781717353 : ℝ) * r13 +
      (219263070388043713 / 387020781717353 : ℝ) * r14 +
      (36417459717772709 / 55288683102479 : ℝ) * r15 +
      (36417459717772709 / 55288683102479 : ℝ) * r16 +
      (36417459717772709 / 55288683102479 : ℝ) * r17 +
      (36417459717772709 / 55288683102479 : ℝ) * r18 +
      (36417459717772709 / 55288683102479 : ℝ) * r19 +
      (1550231763080000 / 55288683102479 : ℝ) * r20 +
      (1550231763080000 / 55288683102479 : ℝ) * r21 +
      (36417459717772709 / 55288683102479 : ℝ) * r22 +
      (36417459717772709 / 55288683102479 : ℝ) * r23 +
      (-36417459717772709 / 55288683102479 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : 0 ≤ (a + 20 * w / 29 - 4 / 29))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-4249572427 * a / 2709536 - 53724532 * p / 84673 - 322770557 * w / 677384 + 1749180191 / 9483376) +
      (53809205 / 84673) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224) +
      (11805162 / 423365) * max 0 (95 * a / 12 + 4 * w - 1) +
      (11805162 / 423365) * max 0 (-95 * a / 12 - 4 * w + 1)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (2 * w) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (5 * a - 9 / 28) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r17
  have r18 := rows.clipped (-5 * a - 4 * w + 1) (35 * a / 12)
  rw [show (35 * a / 12) - (-5 * a - 4 * w + 1) = (95 * a / 12 + 4 * w - 1) by ring] at r18
  have r19 := rows.clipped (35 * a / 12) (-5 * a - 4 * w + 1)
  rw [show (-5 * a - 4 * w + 1) - (35 * a / 12) = (-95 * a / 12 - 4 * w + 1) by ring] at r19
  have r20 := clipped_slope rows.monotone rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((5 * a / 4) - (-7 * a / 2 + 37 / 84)) = (19 * a / 32 - 37 / 672) by ring] at r20
  rw [max_eq_right (show 0 ≤ (19 * a / 32 - 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r20
  have r21 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r24
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (53809205 / 84673 : ℝ) * r0 +
      (53809205 / 84673 : ℝ) * r1 +
      (53809205 / 84673 : ℝ) * r2 +
      (53809205 / 84673 : ℝ) * r3 +
      (53809205 / 84673 : ℝ) * r4 +
      (53809205 / 84673 : ℝ) * r5 +
      (53809205 / 84673 : ℝ) * r6 +
      (53809205 / 84673 : ℝ) * r7 +
      (53809205 / 84673 : ℝ) * r8 +
      (53809205 / 84673 : ℝ) * r9 +
      (53809205 / 84673 : ℝ) * r10 +
      (53809205 / 84673 : ℝ) * r11 +
      (53809205 / 84673 : ℝ) * r12 +
      (53809205 / 84673 : ℝ) * r13 +
      (53809205 / 84673 : ℝ) * r14 +
      (53809205 / 84673 : ℝ) * r15 +
      (53809205 / 84673 : ℝ) * r16 +
      (53809205 / 84673 : ℝ) * r17 +
      (11805162 / 423365 : ℝ) * r18 +
      (11805162 / 423365 : ℝ) * r19 +
      (53809205 / 84673 : ℝ) * r20 +
      (53809205 / 84673 : ℝ) * r21 +
      (-53809205 / 84673 : ℝ) * r22 +
      (1 : ℝ) * r23 +
      (1 : ℝ) * r24
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-1195177 * a / 13965120 - 5027549 * p / 310336 + 7399647 * w / 3103360 + 690612817 / 4170915840) +
      (180553 / 358080) * max 0 (-20 * a / 3 - 4 * w + 37 / 42) +
      (159371 / 4655040) * max 0 (79 * a / 12 + 6 * w - 1) +
      (73343431 / 18620160) * max 0 (10 * a / 3 + 2 * w - 37 / 84)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 * a / 4) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-6 * a - 5 * w + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-8 * a - 2 * w + 1) (-79 * a / 12 - 4 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-79 * a / 12 - 4 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := rows.lip (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 : P (7 * a / 4) ≤ P (-35 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 : P (-35 * a / 12 + 37 / 84) ≤ P (11 * a / 6) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r22 : P (11 * a / 6) ≤ P (-17 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 : P (-17 * a / 6 + 37 / 84) ≤ P (23 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 : P (23 * a / 12) ≤ P (-6 * a - 4 * w + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 : P (-6 * a - 4 * w + 1) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := rows.lip (-2 * a / 3 - 4 * w + 47 / 84) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r28 : P (-2 * a + 37 / 84) ≤ P (-11 * a / 6 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r29 := rows.lip (10 * a / 3) (-5 * a / 4 - 2 * w + 47 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r30 := rows.lip (-5 * a / 4 - 2 * w + 47 / 84) (2 * a + 2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r31 := rows.lip (55 * a / 12) (-4 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r32 := rows.lip (-4 * a - 3 * w + 1) (-6 * a + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r33 := rows.lip (-6 * a + 1) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r34 := rows.clipped (5 * a - 9 / 28) (-5 * a / 3 - 4 * w + 47 / 84)
  rw [show (-5 * a / 3 - 4 * w + 47 / 84) - (5 * a - 9 / 28) = (-20 * a / 3 - 4 * w + 37 / 42) by ring] at r34
  have r35 := rows.clipped (-67 * a / 12 - 4 * w + 1) (a + 2 * w)
  rw [show (a + 2 * w) - (-67 * a / 12 - 4 * w + 1) = (79 * a / 12 + 6 * w - 1) by ring] at r35
  have r36 := rows.clipped (-4 * a / 3 + 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-4 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r36
  have r37 := rows.clipped (-7 * a / 3 + 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (-7 * a / 3 + 37 / 84) = (10 * a / 3 + 2 * w - 37 / 84) by ring] at r37
  have r38 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r39 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r40 := rows.growthTwo
  have hr41D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr41D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr41D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r41 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr41D0, hr41D1, hr41D2])
  rw [Fin.sum_univ_three] at r41
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r41
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r41
  have hr42D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-11 * a / 6 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r42 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-2 * a + 37 / 84) + (-11 * a / 6 + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-11 * a / 6 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 1 = (-2 * a + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 2 = (-11 * a / 6 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a + 37 / 84), (-11 * a / 6 + 37 / 84), (-a + 37 / 84)] : Fin 4 → ℝ) 3 = (-a + 37 / 84) by rfl] at r42
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-11 * a / 6 + 37 / 84) - a = (-17 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r42
  have hr43D0 : (if (2 * a) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr43D1 : (if (2 * a) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr43D2 : (if (2 * a) ≤ (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r43 := rows.denseThree hD ![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-a + 37 / 84) + (2 * a + 2 * w) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr43D0, hr43D1, hr43D2])
  rw [Fin.sum_univ_three] at r43
  simp only [windowMass,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-a + 37 / 84), (2 * a + 2 * w), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r43
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r43
  have r44 := rows.pair (-7 * a / 3 + 37 / 84) (-4 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  simp only [windowMass] at r44
  rw [show (-7 * a / 3 + 37 / 84) + (-4 * a / 3 + 37 / 84) - (1 + a) / 2 = (-25 * a / 6 + 8 / 21) by ring,
    show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    max_eq_left (show (-25 * a / 6 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])),
    add_zero] at r44
  have hr45D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr45D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr45D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (10 * a / 3) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr45D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r45 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-7 * a / 3 + 37 / 84) + (10 * a / 3) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 = (10 * a / 3) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr45D0, hr45D1, hr45D2, hr45D3])
  rw [Fin.sum_univ_four] at r45
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 = (10 * a / 3) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-7 * a / 3 + 37 / 84), (10 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] at r45
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (10 * a / 3) - a = (7 * a / 3) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r45
  have hr46D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr46D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr46D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (7 * a / 3) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr46D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r46 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-4 * a / 3 + 37 / 84) + (7 * a / 3) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 = (7 * a / 3) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr46D0, hr46D1, hr46D2, hr46D3])
  rw [Fin.sum_univ_four] at r46
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 1 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 2 = (7 * a / 3) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-4 * a / 3 + 37 / 84), (7 * a / 3), (43 * a / 12)] : Fin 4 → ℝ) 3 = (43 * a / 12) by rfl] at r46
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (7 * a / 3) - a = (4 * a / 3) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r46
  have hr47D0 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-4 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr47D1 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr47D2 : (if (2 * a) ≤ (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r47 := rows.denseThree hD ![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-4 * a / 3 + 37 / 84) + (37 / 84) + (43 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_three,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr47D0, hr47D1, hr47D2])
  rw [Fin.sum_univ_three] at r47
  simp only [windowMass,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 0 = (-4 * a / 3 + 37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-4 * a / 3 + 37 / 84), (37 / 84), (43 * a / 12)] : Fin 3 → ℝ) 2 = (43 * a / 12) by rfl] at r47
  rw [show (-4 * a / 3 + 37 / 84) - a = (-7 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring] at r47
  have hr48D0 : (if (2 * a) ≤ (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-67 * a / 12 - 4 * w + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr48D1 : (if (2 * a) ≤ (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr48D2 : (if (2 * a) ≤ (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr48D3 : (if (2 * a) ≤ (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r48 := rows.denseThree hD ![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-67 * a / 12 - 4 * w + 1) + (2 * a + 2 * w) + (2 * a + 2 * w) + (31 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 0 = (-67 * a / 12 - 4 * w + 1) by rfl,
        show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 3 = (31 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr48D0, hr48D1, hr48D2, hr48D3])
  rw [Fin.sum_univ_four] at r48
  simp only [windowMass,
    show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 0 = (-67 * a / 12 - 4 * w + 1) by rfl,
    show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-67 * a / 12 - 4 * w + 1), (2 * a + 2 * w), (2 * a + 2 * w), (31 * a / 12)] : Fin 4 → ℝ) 3 = (31 * a / 12) by rfl] at r48
  rw [show (-67 * a / 12 - 4 * w + 1) - a = (-79 * a / 12 - 4 * w + 1) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring] at r48
  have hr49D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a / 3 - 4 * w + 47 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have hr49D3 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    exact ite_eq_left h
  have r49 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (-2 * a / 3 - 4 * w + 47 / 84) + (2 * a + 2 * w) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (-2 * a / 3 - 4 * w + 47 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr49D0, hr49D1, hr49D2, hr49D3])
  rw [Fin.sum_univ_four] at r49
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 1 = (-2 * a / 3 - 4 * w + 47 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 2 = (2 * a + 2 * w) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (-2 * a / 3 - 4 * w + 47 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 4 → ℝ) 3 = (2 * a + 2 * w) by rfl] at r49
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (-2 * a / 3 - 4 * w + 47 / 84) - a = (-5 * a / 3 - 4 * w + 47 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r49
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (449169 / 95488 : ℝ) * r0 +
      (449169 / 95488 : ℝ) * r1 +
      (449169 / 95488 : ℝ) * r2 +
      (449169 / 95488 : ℝ) * r3 +
      (449169 / 95488 : ℝ) * r4 +
      (449169 / 95488 : ℝ) * r5 +
      (449169 / 95488 : ℝ) * r6 +
      (449169 / 95488 : ℝ) * r7 +
      (449169 / 95488 : ℝ) * r8 +
      (5600477 / 1241344 : ℝ) * r9 +
      (5 / 26 : ℝ) * r10 +
      (5600477 / 1241344 : ℝ) * r11 +
      (83369671 / 18620160 : ℝ) * r12 +
      (7 / 13 : ℝ) * r13 +
      (7 / 13 : ℝ) * r14 +
      (7 / 13 : ℝ) * r15 +
      (7 / 13 : ℝ) * r16 +
      (7 / 13 : ℝ) * r17 +
      (159371 / 4655040 : ℝ) * r18 +
      (4884317 / 1241344 : ℝ) * r19 +
      (4884317 / 1241344 : ℝ) * r20 +
      (4884317 / 1241344 : ℝ) * r21 +
      (4884317 / 1241344 : ℝ) * r22 +
      (5170781 / 1241344 : ℝ) * r23 +
      (5170781 / 1241344 : ℝ) * r24 +
      (5170781 / 1241344 : ℝ) * r25 +
      (5170781 / 1241344 : ℝ) * r26 +
      (180553 / 358080 : ℝ) * r27 +
      (3 / 13 : ℝ) * r28 +
      (5 / 26 : ℝ) * r29 +
      (5 / 26 : ℝ) * r30 +
      (7 / 13 : ℝ) * r31 +
      (7 / 13 : ℝ) * r32 +
      (7 / 13 : ℝ) * r33 +
      (180553 / 358080 : ℝ) * r34 +
      (159371 / 4655040 : ℝ) * r35 +
      (3308765 / 1241344 : ℝ) * r36 +
      (5927989 / 4655040 : ℝ) * r37 +
      (449169 / 95488 : ℝ) * r38 +
      (-353681 / 95488 : ℝ) * r39 +
      (5170781 / 1241344 : ℝ) * r40 +
      (4 / 13 : ℝ) * r41 +
      (3 / 13 : ℝ) * r42 +
      (3 / 13 : ℝ) * r43 +
      (2879069 / 1241344 : ℝ) * r44 +
      (5 / 26 : ℝ) * r45 +
      (5 / 26 : ℝ) * r46 +
      (2 / 13 : ℝ) * r47 +
      (159371 / 4655040 : ℝ) * r48 +
      (180553 / 358080 : ℝ) * r49
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-7943051 * a / 3447322 - 3204585095 * p / 5170983 + 841317607 * w / 6894644 - 481754563 / 868725144) +
      (1528844525 / 15512949) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (-8 * a - 2 * w + 1) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (19 * a / 12) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((5 / 42) - (5 * a / 4)) = (-5 * a / 32 + 5 / 336) by ring] at r22
  rw [max_eq_right (show 0 ≤ (-5 * a / 32 + 5 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (3209756078 / 5170983 : ℝ) * r0 +
      (3209756078 / 5170983 : ℝ) * r1 +
      (3209756078 / 5170983 : ℝ) * r2 +
      (3209756078 / 5170983 : ℝ) * r3 +
      (3209756078 / 5170983 : ℝ) * r4 +
      (3209756078 / 5170983 : ℝ) * r5 +
      (3209756078 / 5170983 : ℝ) * r6 +
      (3209756078 / 5170983 : ℝ) * r7 +
      (3209756078 / 5170983 : ℝ) * r8 +
      (3209756078 / 5170983 : ℝ) * r9 +
      (3209756078 / 5170983 : ℝ) * r10 +
      (3209756078 / 5170983 : ℝ) * r11 +
      (3209756078 / 5170983 : ℝ) * r12 +
      (3209756078 / 5170983 : ℝ) * r13 +
      (7726536115 / 20683932 : ℝ) * r14 +
      (5112488197 / 20683932 : ℝ) * r15 +
      (3209756078 / 5170983 : ℝ) * r16 +
      (8100423709 / 15512949 : ℝ) * r17 +
      (1528844525 / 15512949 : ℝ) * r18 +
      (3209756078 / 5170983 : ℝ) * r19 +
      (3209756078 / 5170983 : ℝ) * r20 +
      (1528844525 / 15512949 : ℝ) * r21 +
      (3209756078 / 5170983 : ℝ) * r22 +
      (3209756078 / 5170983 : ℝ) * r23 +
      (-3209756078 / 5170983 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_9 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (_hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-68526299156773229 * a / 108531964904250 - 448642403628204 * p / 723546432695 + 94052457516797 * w / 2894185730780 + 258995789719460209 / 4051860023092000) +
      (449365950060899 / 723546432695) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (5821879588000 / 144709286539) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (19 * a / 12) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((4 * a / 3) - (-8 * a - 2 * w + 1)) = (7 * a / 6 + w / 4 - 1 / 8) by ring] at r21
  have r22 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r22
  have r23 := clipped_slope rows.monotone rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((5 / 42) - (5 * a / 4)) = (-5 * a / 32 + 5 / 336) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-5 * a / 32 + 5 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r23
  have r24 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r27
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (449365950060899 / 723546432695 : ℝ) * r0 +
      (449365950060899 / 723546432695 : ℝ) * r1 +
      (449365950060899 / 723546432695 : ℝ) * r2 +
      (449365950060899 / 723546432695 : ℝ) * r3 +
      (449365950060899 / 723546432695 : ℝ) * r4 +
      (449365950060899 / 723546432695 : ℝ) * r5 +
      (449365950060899 / 723546432695 : ℝ) * r6 +
      (449365950060899 / 723546432695 : ℝ) * r7 +
      (449365950060899 / 723546432695 : ℝ) * r8 +
      (449365950060899 / 723546432695 : ℝ) * r9 +
      (449365950060899 / 723546432695 : ℝ) * r10 +
      (449365950060899 / 723546432695 : ℝ) * r11 +
      (449365950060899 / 723546432695 : ℝ) * r12 +
      (449365950060899 / 723546432695 : ℝ) * r13 +
      (6847063907283516 / 18088660817375 : ℝ) * r14 +
      (4387084844238959 / 18088660817375 : ℝ) * r15 +
      (449365950060899 / 723546432695 : ℝ) * r16 +
      (420256552120899 / 723546432695 : ℝ) * r17 +
      (5821879588000 / 144709286539 : ℝ) * r18 +
      (449365950060899 / 723546432695 : ℝ) * r19 +
      (449365950060899 / 723546432695 : ℝ) * r20 +
      (449365950060899 / 723546432695 : ℝ) * r21 +
      (5821879588000 / 144709286539 : ℝ) * r22 +
      (449365950060899 / 723546432695 : ℝ) * r23 +
      (449365950060899 / 723546432695 : ℝ) * r24 +
      (-449365950060899 / 723546432695 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_10 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (_hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-14064960633179 * a / 857981132970 - 111892380 * p / 188207 + 274132042061 * w / 8799806492 + 14351562835704343 / 2402347172316000) +
      (112080587 / 188207) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (2282354635761172 / 3860915098365) * max 0 (-9 * a / 4 + 1179 / 5600) +
      (84893983216 / 2199951623) * max 0 (47 * a / 32 + 9 * w / 8 - 47 / 224)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (19 * a / 12) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((4 * a / 3) - (-8 * a - 2 * w + 1)) = (7 * a / 6 + w / 4 - 1 / 8) by ring] at r20
  have r21 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-a + 6 / 25) - (5 * a - 9 / 28)) = (-9 * a / 4 + 1179 / 5600) by ring] at r21
  have r22 := clipped_slope rows.monotone hL (-7 * a - 3 * w + 1) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (3 / 8) * ((-37 * a / 12 + 37 / 84) - (-7 * a - 3 * w + 1)) = (47 * a / 32 + 9 * w / 8 - 47 / 224) by ring] at r22
  have r23 := clipped_slope rows.monotone rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((5 / 42) - (5 * a / 4)) = (-5 * a / 32 + 5 / 336) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-5 * a / 32 + 5 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r23
  have r24 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r27 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r27
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (112080587 / 188207 : ℝ) * r0 +
      (112080587 / 188207 : ℝ) * r1 +
      (112080587 / 188207 : ℝ) * r2 +
      (112080587 / 188207 : ℝ) * r3 +
      (112080587 / 188207 : ℝ) * r4 +
      (112080587 / 188207 : ℝ) * r5 +
      (112080587 / 188207 : ℝ) * r6 +
      (112080587 / 188207 : ℝ) * r7 +
      (112080587 / 188207 : ℝ) * r8 +
      (112080587 / 188207 : ℝ) * r9 +
      (112080587 / 188207 : ℝ) * r10 +
      (112080587 / 188207 : ℝ) * r11 +
      (112080587 / 188207 : ℝ) * r12 +
      (112080587 / 188207 : ℝ) * r13 +
      (2282354635761172 / 3860915098365 : ℝ) * r14 +
      (16888381671293 / 3860915098365 : ℝ) * r15 +
      (1225215998227 / 2199951623 : ℝ) * r16 +
      (84893983216 / 2199951623 : ℝ) * r17 +
      (112080587 / 188207 : ℝ) * r18 +
      (112080587 / 188207 : ℝ) * r19 +
      (112080587 / 188207 : ℝ) * r20 +
      (2282354635761172 / 3860915098365 : ℝ) * r21 +
      (84893983216 / 2199951623 : ℝ) * r22 +
      (112080587 / 188207 : ℝ) * r23 +
      (112080587 / 188207 : ℝ) * r24 +
      (-112080587 / 188207 : ℝ) * r25 +
      (1 : ℝ) * r26 +
      (1 : ℝ) * r27
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_11 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-8797621897355997 * a / 6018191157700 - 38112231228423 * p / 60181911577 - 38112231228423 * w / 481455292616 + 50140676321162393 / 337018704831200) +
      (652592233362697 / 5897827334546) * max 0 (28 * a / 3 + 2 * w - 1) +
      (3088304254357303 / 5897827334546) * max 0 (7 * a / 6 + w / 4 - 1 / 8) +
      (38172413140000 / 60181911577) * max 0 (5 * a / 12 + w / 4 - 37 / 672)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (2 * w) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := hL (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := hL (19 * a / 12) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (-7 * a - 3 * w + 1) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := rows.clipped (-8 * a - 2 * w + 1) (4 * a / 3)
  rw [show (4 * a / 3) - (-8 * a - 2 * w + 1) = (28 * a / 3 + 2 * w - 1) by ring] at r19
  have r20 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((4 * a / 3) - (-8 * a - 2 * w + 1)) = (7 * a / 6 + w / 4 - 1 / 8) by ring] at r20
  have r21 := clipped_slope rows.monotone rows.purity (-10 * a / 3 + 37 / 84) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((2 * w) - (-10 * a / 3 + 37 / 84)) = (5 * a / 12 + w / 4 - 37 / 672) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((5 / 42) - (5 * a / 4)) = (-5 * a / 32 + 5 / 336) by ring] at r22
  rw [max_eq_right (show 0 ≤ (-5 * a / 32 + 5 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r26 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (38172413140000 / 60181911577 : ℝ) * r0 +
      (38172413140000 / 60181911577 : ℝ) * r1 +
      (38172413140000 / 60181911577 : ℝ) * r2 +
      (38172413140000 / 60181911577 : ℝ) * r3 +
      (38172413140000 / 60181911577 : ℝ) * r4 +
      (38172413140000 / 60181911577 : ℝ) * r5 +
      (38172413140000 / 60181911577 : ℝ) * r6 +
      (38172413140000 / 60181911577 : ℝ) * r7 +
      (38172413140000 / 60181911577 : ℝ) * r8 +
      (38172413140000 / 60181911577 : ℝ) * r9 +
      (38172413140000 / 60181911577 : ℝ) * r10 +
      (38172413140000 / 60181911577 : ℝ) * r11 +
      (38172413140000 / 60181911577 : ℝ) * r12 +
      (129866416518182 / 1504547789425 : ℝ) * r13 +
      (824443911981818 / 1504547789425 : ℝ) * r14 +
      (38172413140000 / 60181911577 : ℝ) * r15 +
      (38172413140000 / 60181911577 : ℝ) * r16 +
      (38172413140000 / 60181911577 : ℝ) * r17 +
      (38172413140000 / 60181911577 : ℝ) * r18 +
      (652592233362697 / 5897827334546 : ℝ) * r19 +
      (3088304254357303 / 5897827334546 : ℝ) * r20 +
      (38172413140000 / 60181911577 : ℝ) * r21 +
      (38172413140000 / 60181911577 : ℝ) * r22 +
      (38172413140000 / 60181911577 : ℝ) * r23 +
      (-38172413140000 / 60181911577 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_four_leaf_12 (rows : O2LeftRows P a p w)
    (hlo : 1867 / 20000 ≤ a) (hhi : a ≤ 1877 / 20000) (gates : O2LeftGates 4 a p w)
    (_hc0 : 0 ≤ (-29 * a / 60 - w + 47 / 420))
    (_hc1 : 0 ≤ (-a - 30 * w / 43 + 6 / 43))
    (_hc2 : 0 ≤ (-a / 2 - w + 47 / 420))
    (_hc3 : (a + 20 * w / 29 - 4 / 29) ≤ 0)
    (_hc4 : 0 ≤ (a + 5 * w / 6 - 37 / 252))
    (_hc5 : 0 ≤ (13 * a / 16 + w - 47 / 336))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-1779976986733 * a / 1316895450 - 111892380 * p / 188207 + 95231909281 * w / 2984963020 + 109376566738769 / 835789645600) +
      (112080587 / 188207) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r2 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r3 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r4 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r5 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r6 := hL (5 * a / 4) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r7 := rows.purity (5 * a / 4) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r8 := rows.purity (-6 * a - 5 * w + 1) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r9 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r11 := rows.purity (4 * a / 3) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r12 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r13 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r14 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r15 := rows.purity (3 * a / 2) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r16 := rows.purity (-19 * a / 6 + 37 / 84) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r17 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r18 := hL (19 * a / 12) (-7 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r19 := hL (-7 * a - 3 * w + 1) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r20 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r21 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  rw [show (1 / 8) * ((4 * a / 3) - (-8 * a - 2 * w + 1)) = (7 * a / 6 + w / 4 - 1 / 8) by ring] at r21
  have r22 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r23 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r24 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3, _hc4, _hc5])
  have r25 := rows.soft
  rw [show (37 / 84 : ℝ) - 3 * a = (-3 * a + 37 / 84) by ring] at r25
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (112080587 / 188207 : ℝ) * r0 +
      (112080587 / 188207 : ℝ) * r1 +
      (112080587 / 188207 : ℝ) * r2 +
      (112080587 / 188207 : ℝ) * r3 +
      (112080587 / 188207 : ℝ) * r4 +
      (112080587 / 188207 : ℝ) * r5 +
      (127340974824 / 3731203775 : ℝ) * r6 +
      (2094656662451 / 3731203775 : ℝ) * r7 +
      (112080587 / 188207 : ℝ) * r8 +
      (112080587 / 188207 : ℝ) * r9 +
      (112080587 / 188207 : ℝ) * r10 +
      (112080587 / 188207 : ℝ) * r11 +
      (112080587 / 188207 : ℝ) * r12 +
      (112080587 / 188207 : ℝ) * r13 +
      (112080587 / 188207 : ℝ) * r14 +
      (112080587 / 188207 : ℝ) * r15 +
      (112080587 / 188207 : ℝ) * r16 +
      (112080587 / 188207 : ℝ) * r17 +
      (112080587 / 188207 : ℝ) * r18 +
      (112080587 / 188207 : ℝ) * r19 +
      (112080587 / 188207 : ℝ) * r20 +
      (112080587 / 188207 : ℝ) * r21 +
      (112080587 / 188207 : ℝ) * r22 +
      (-112080587 / 188207 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25
  exact hbound.trans hcost

end O2LeftFourCertificatesCell03

end Erdos361.Row6
