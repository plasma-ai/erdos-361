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


namespace O2LeftFiveCertificatesCell02

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_1 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (25764127 * a / 96399894 - 1294761 * w / 16066649 + 232518455 / 2699197032) +
      (1866248 / 16066649) * max 0 (-65 * a / 12 + w + 37 / 84) +
      (20985 / 16066649) * max 0 (-43 * a / 4 + 1) +
      (24976 / 945097) * max 0 (6 * a - 47 / 84) +
      (933124 / 16066649) * max 0 (35 * a / 4 + w - 37 / 42)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (19 * a / 4 + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.lip (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 : P (-9 * a + 1) ≤ P (61 * a / 4 + 3 * w - 121 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 : P (7 * a / 4) ≤ P (61 * a / 4 + 3 * w - 121 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 : P (23 * a / 12) ≤ P (12 * a + w - 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 : P (61 * a / 4 + 3 * w - 121 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 : P (12 * a + w - 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 : P (a + 2 * w) ≤ P (23 * a / 4 + 2 * w - 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 : P (-2 * a + 37 / 84) ≤ P (11 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 : P (-8 * a + 1) ≤ P (-23 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 : P (89 * a / 12 + w - 37 / 84) ≤ P (41 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 : P (3 * a + w) ≤ P (-7 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 : P (-a + 37 / 84) ≤ P (15 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := rows.lip (55 * a / 12) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.lip (-a / 12 + 37 / 84) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := clipped_slope rows.monotone rows.purity (19 * a / 4 + 2 * w - 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (19 * a / 4 + 2 * w - 37 / 84)) = (-a - w / 4 + 37 / 336) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-a - w / 4 + 37 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r23
  have r24 := rows.clipped (55 * a / 6 + 3 * w - 37 / 42) (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (55 * a / 6 + 3 * w - 37 / 42) = (-73 * a / 6 - 3 * w + 37 / 28) by ring] at r24
  rw [max_eq_left (show (-73 * a / 6 - 3 * w + 37 / 28) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r24
  have r25 := rows.clipped (61 * a / 4 + 3 * w - 121 / 84) (-35 * a / 12 + 37 / 84)
  rw [show (-35 * a / 12 + 37 / 84) - (61 * a / 4 + 3 * w - 121 / 84) = (-109 * a / 6 - 3 * w + 79 / 42) by ring] at r25
  rw [max_eq_left (show (-109 * a / 6 - 3 * w + 79 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r25
  have r26 := rows.clipped (77 * a / 12 + w - 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (77 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r26
  have r27 := rows.clipped (11 * a / 4) (-8 * a + 1)
  rw [show (-8 * a + 1) - (11 * a / 4) = (-43 * a / 4 + 1) by ring] at r27
  have r28 := rows.clipped (89 * a / 12 + w - 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (89 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r28
  have r29 := rows.clipped (23 * a / 12) (55 * a / 6 + 3 * w - 37 / 42)
  rw [show (55 * a / 6 + 3 * w - 37 / 42) - (23 * a / 12) = (29 * a / 4 + 3 * w - 37 / 42) by ring] at r29
  rw [max_eq_left (show (29 * a / 4 + 3 * w - 37 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r29
  have r30 := rows.clipped (-9 * a / 4 + 37 / 84) (23 * a / 4 + 2 * w - 37 / 84)
  rw [show (23 * a / 4 + 2 * w - 37 / 84) - (-9 * a / 4 + 37 / 84) = (8 * a + 2 * w - 37 / 42) by ring] at r30
  rw [max_eq_left (show (8 * a + 2 * w - 37 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r30
  have r31 := rows.clipped (-7 * a + 1) (-a + 37 / 84)
  rw [show (-a + 37 / 84) - (-7 * a + 1) = (6 * a - 47 / 84) by ring] at r31
  have r32 := rows.clipped (-7 * a / 3 + 37 / 84) (77 * a / 12 + w - 37 / 84)
  rw [show (77 * a / 12 + w - 37 / 84) - (-7 * a / 3 + 37 / 84) = (35 * a / 4 + w - 37 / 42) by ring] at r32
  have r33 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r34 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r35 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r36 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r37 := rows.growthTwo
  have hr38D0 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-23 * a / 12 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D1 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D2 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (29 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D3 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r38 := rows.denseThree hD ![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-23 * a / 12 + 37 / 84) + (-a + 37 / 84) + (29 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-23 * a / 12 + 37 / 84) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr38D0, hr38D1, hr38D2, hr38D3])
  rw [Fin.sum_univ_four] at r38
  simp only [windowMass,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-23 * a / 12 + 37 / 84) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r38
  rw [show (-23 * a / 12 + 37 / 84) - a = (-35 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (29 * a / 12) - a = (17 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r38
  have hr39D0 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr39D1 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr39D2 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r39 := rows.denseThree hD ![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (37 / 84) + (2 * a + 2 * w) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr39D0, hr39D1, hr39D2])
  rw [Fin.sum_univ_three] at r39
  simp only [windowMass,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r39
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r39
  have hr40D0 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr40D2 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr40D3 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r40 := rows.denseThree hD ![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (-3 * a + 37 / 84) + (-9 * a / 4 + 37 / 84) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr40D0, hr40D2, hr40D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r40
  simp only [windowMass,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] at r40
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r40
  have hr41D0 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D1 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D2 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D3 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r41 := rows.denseThree hD ![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (2 * a + w) + (2 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr41D0, hr41D1, hr41D2, hr41D3])
  rw [Fin.sum_univ_four] at r41
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r41
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r41
  have hr42D0 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r42 := rows.denseThree hD ![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (11 * a / 4) + (11 * a / 4) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r42
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r42
  have hr43D0 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-8 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr43D2 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr43D3 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r43 := rows.denseThree hD ![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-8 * a + 1) + (-3 * a + 37 / 84) + (-9 * a / 4 + 37 / 84) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr43D0, hr43D2, hr43D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r43
  simp only [windowMass,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r43
  rw [show (-8 * a + 1) - a = (-9 * a + 1) by ring,
    show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r43
  have hr44D0 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (41 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr44D1 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr44D2 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r44 := rows.denseThree hD ![(41 * a / 12), (43 * a / 12), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (41 * a / 12) + (43 * a / 12) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (41 * a / 12) by rfl,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr44D0, hr44D1, hr44D2])
  rw [Fin.sum_univ_three] at r44
  simp only [windowMass,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (41 * a / 12) by rfl,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r44
  rw [show (41 * a / 12) - a = (29 * a / 12) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r44
  have hr45D0 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D1 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D2 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D3 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r45 := rows.denseThree hD ![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (31 * a / 12) + (31 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr45D0, hr45D1, hr45D2, hr45D3])
  rw [Fin.sum_univ_four] at r45
  simp only [windowMass,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r45
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r45
  have hr46D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr46D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr46D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r46 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr46D0, hr46D1, hr46D2])
  rw [Fin.sum_univ_three] at r46
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r46
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r46
  have hr47D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr47D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr47D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r47 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr47D0, hr47D1, hr47D2])
  rw [Fin.sum_univ_three] at r47
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r47
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r47
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4413800 / 16066649 : ℝ) * r0 +
      (4413800 / 16066649 : ℝ) * r1 +
      (1866248 / 16066649 : ℝ) * r2 +
      (149856 / 945097 : ℝ) * r3 +
      (933124 / 16066649 : ℝ) * r4 +
      (933124 / 16066649 : ℝ) * r5 +
      (933124 / 16066649 : ℝ) * r6 +
      (933124 / 16066649 : ℝ) * r7 +
      (361637 / 16066649 : ℝ) * r8 +
      (1803293 / 16066649 : ℝ) * r9 +
      (382622 / 16066649 : ℝ) * r10 +
      (3098054 / 16066649 : ℝ) * r11 +
      (3098054 / 16066649 : ℝ) * r12 +
      (382622 / 16066649 : ℝ) * r13 +
      (1614428 / 16066649 : ℝ) * r14 +
      (933124 / 16066649 : ℝ) * r15 +
      (933124 / 16066649 : ℝ) * r16 +
      (933124 / 16066649 : ℝ) * r17 +
      (891154 / 16066649 : ℝ) * r18 +
      (49952 / 945097 : ℝ) * r19 +
      (933124 / 16066649 : ℝ) * r20 +
      (933124 / 16066649 : ℝ) * r21 +
      (2227885 / 16066649 : ℝ) * r22 +
      (149856 / 945097 : ℝ) * r23 +
      (382622 / 16066649 : ℝ) * r24 +
      (933124 / 16066649 : ℝ) * r25 +
      (933124 / 16066649 : ℝ) * r26 +
      (20985 / 16066649 : ℝ) * r27 +
      (933124 / 16066649 : ℝ) * r28 +
      (382622 / 16066649 : ℝ) * r29 +
      (1614428 / 16066649 : ℝ) * r30 +
      (24976 / 945097 : ℝ) * r31 +
      (933124 / 16066649 : ℝ) * r32 +
      (1210821 / 16066649 : ℝ) * r33 +
      (4413800 / 16066649 : ℝ) * r34 +
      (403607 / 16066649 : ℝ) * r35 +
      (10038421 / 16066649 : ℝ) * r36 +
      (3480676 / 16066649 : ℝ) * r37 +
      (933124 / 16066649 : ℝ) * r38 +
      (74928 / 945097 : ℝ) * r39 +
      (49952 / 945097 : ℝ) * r40 +
      (403607 / 32133298 : ℝ) * r41 +
      (403607 / 32133298 : ℝ) * r42 +
      (361637 / 16066649 : ℝ) * r43 +
      (933124 / 16066649 : ℝ) * r44 +
      (466562 / 16066649 : ℝ) * r45 +
      (933124 / 16066649 : ℝ) * r46 +
      (11631864 / 16066649 : ℝ) * r47
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_2 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (49 * a / 16 + 3 * w / 8 - 23 / 112) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := hL (-19 * a / 6 + 37 / 84) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-19 * a / 6 + 37 / 84) - (5 * a - 9 / 28)) = (-49 * a / 16 + 2 / 7) by ring] at r13
  have r14 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((a + w / 2) - (-6 * a - 5 * w + 1)) = (7 * a / 8 + 11 * w / 16 - 1 / 8) by ring] at r14
  rw [max_eq_right (show 0 ≤ (7 * a / 8 + 11 * w / 16 - 1 / 8) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r14
  have r15 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hr18D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr18D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr18D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r18 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr18D0, hr18D1, hr18D2])
  rw [Fin.sum_univ_three] at r18
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r18
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r18
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (1 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (-1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_3 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + w / 2))
    (hD : T7.DenseBelow P (3 / 8) (6 / 25))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-14711 * a / 19808 - 167 * w / 2476 + 74429 / 415968) +
      (313 / 619) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (313 / 619) * max 0 (7 * a / 6 + w / 4 - 1 / 8)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (13 * a / 12) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (-6 * a - 5 * w + 1)) = (29 * a / 96 + 5 * w / 8 - 47 / 672) by ring] at r20
  have r21 := clipped_slope rows.monotone rows.purity (-8 * a - 2 * w + 1) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((4 * a / 3) - (-8 * a - 2 * w + 1)) = (7 * a / 6 + w / 4 - 1 / 8) by ring] at r21
  have r22 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-10 * a / 3 + 37 / 84) - (-6 * a - 5 * w + 1)) = (a / 3 + 5 * w / 8 - 47 / 672) by ring] at r22
  rw [max_eq_right (show 0 ≤ (a / 3 + 5 * w / 8 - 47 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r22
  have r23 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hr26D0 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr26D1 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr26D2 : (if (6 / 25) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((6 / 25) : ℝ) ≤ (37 / 84) := (by norm_num)
    exact ite_eq_left h
  have r26 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr26D0, hr26D1, hr26D2])
  rw [Fin.sum_univ_three] at r26
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r26
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1 : ℝ) * r3 +
      (313 / 619 : ℝ) * r4 +
      (313 / 619 : ℝ) * r5 +
      (313 / 619 : ℝ) * r6 +
      (313 / 619 : ℝ) * r7 +
      (313 / 619 : ℝ) * r8 +
      (313 / 619 : ℝ) * r9 +
      (313 / 619 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (1 : ℝ) * r19 +
      (313 / 619 : ℝ) * r20 +
      (313 / 619 : ℝ) * r21 +
      (306 / 619 : ℝ) * r22 +
      (1 : ℝ) * r23 +
      (-1 : ℝ) * r24 +
      (1 : ℝ) * r25 +
      (1 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_4 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (6 / 25))
    (hD : T7.DenseBelow P (3 / 8) (3 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (1865 * a / 3336 - 27 * p / 1112 + 1749 * w / 8896 + 5247 / 124544)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    exact (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (5 * a - 9 / 28) (-a + 6 / 25) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (-a + 6 / 25) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 : P (-3 * a + 37 / 84) ≤ P (7 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := rows.zero (3 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := rows.pair (-2 * a + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r24
  rw [show (-2 * a + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + 8 / 21) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    max_eq_left (show (-9 * a / 2 + 8 / 21) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])),
    add_zero] at r24
  have r25 := rows.repeated 1 (7 * a / 4) (37 / 84) (3 * a / 4) (Or.inl rfl)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by norm_num; linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by norm_num) (by rw [show (7 * a / 4) - a = (3 * a / 4) by ring]; exact min_le_right _ _)
  rw [show repeatedSlotCost a 1 (7 * a / 4) (37 / 84) (3 * a / 4) = (5 * a / 8 - 5 / 84) by
    unfold repeatedSlotCost; norm_num; ring] at r25
  simp only [windowMass, Nat.cast_one, one_mul,
    show (3 : ℝ) - 1 = 2 by norm_num] at r25
  rw [show (7 * a / 4) - a = (3 * a / 4) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    max_eq_left (show (5 * a / 8 - 5 / 84) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])),
    zero_div,
    add_zero] at r25
  have hr26D0 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr26D1 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr26D2 : (if (3 * a) ≤ (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((3 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r26 := rows.denseThree hD ![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-a + 37 / 84) + (-a + 37 / 84) + (-a + 37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr26D0, hr26D1, hr26D2])
  rw [Fin.sum_univ_three] at r26
  simp only [windowMass,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 0 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-a + 37 / 84), (-a + 37 / 84), (-a + 37 / 84)] : Fin 3 → ℝ) 2 = (-a + 37 / 84) by rfl] at r26
  rw [show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r26
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (583 / 1112 : ℝ) * r0 +
      (583 / 1112 : ℝ) * r1 +
      (583 / 1112 : ℝ) * r2 +
      (583 / 1112 : ℝ) * r3 +
      (583 / 1112 : ℝ) * r4 +
      (583 / 1112 : ℝ) * r5 +
      (583 / 1112 : ℝ) * r6 +
      (583 / 1112 : ℝ) * r7 +
      (583 / 1112 : ℝ) * r8 +
      (583 / 1112 : ℝ) * r9 +
      (583 / 1112 : ℝ) * r10 +
      (583 / 1112 : ℝ) * r11 +
      (583 / 1112 : ℝ) * r12 +
      (583 / 1112 : ℝ) * r13 +
      (583 / 1112 : ℝ) * r14 +
      (583 / 1112 : ℝ) * r15 +
      (583 / 1112 : ℝ) * r16 +
      (583 / 1112 : ℝ) * r17 +
      (583 / 1112 : ℝ) * r18 +
      (1 / 2 : ℝ) * r19 +
      (1 / 2 : ℝ) * r20 +
      (583 / 1112 : ℝ) * r21 +
      (-583 / 1112 : ℝ) * r22 +
      (1 / 2 : ℝ) * r23 +
      (1 / 2 : ℝ) * r24 +
      (1 / 2 : ℝ) * r25 +
      (1 / 3 : ℝ) * r26
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_5 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (3 * a))
    (_hD : T7.DenseBelow P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-5 * a / 16 - 5 * p / 8 - 5 * w / 64 + 397 / 2688) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (4 * a / 3) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-13 * a / 6 + 37 / 84) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (-6 * a - 3 * w + 1) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := hL (8 * a / 3) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r24 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-19 * a / 6 + 37 / 84) - (5 * a - 9 / 28)) = (-49 * a / 16 + 2 / 7) by ring] at r24
  have r25 := clipped_slope rows.monotone hL (-13 * a / 6 + 37 / 84) (-6 * a - 3 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-6 * a - 3 * w + 1) - (-13 * a / 6 + 37 / 84)) = (-23 * a / 16 - 9 * w / 8 + 47 / 224) by ring] at r25
  rw [max_eq_right (show 0 ≤ (-23 * a / 16 - 9 * w / 8 + 47 / 224) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r25
  have r26 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r27 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r28 := rows.pure (-13 * a / 6 + 37 / 84) (37 / 84) (3 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r28
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r28
  have r29 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r29
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r29
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (13 / 8 : ℝ) * r0 +
      (13 / 8 : ℝ) * r1 +
      (13 / 8 : ℝ) * r2 +
      (13 / 8 : ℝ) * r3 +
      (13 / 8 : ℝ) * r4 +
      (13 / 8 : ℝ) * r5 +
      (13 / 8 : ℝ) * r6 +
      (13 / 8 : ℝ) * r7 +
      (13 / 8 : ℝ) * r8 +
      (13 / 8 : ℝ) * r9 +
      (13 / 8 : ℝ) * r10 +
      (13 / 8 : ℝ) * r11 +
      (13 / 8 : ℝ) * r12 +
      (13 / 8 : ℝ) * r13 +
      (5 / 8 : ℝ) * r14 +
      (5 / 8 : ℝ) * r15 +
      (5 / 8 : ℝ) * r16 +
      (5 / 8 : ℝ) * r17 +
      (1 / 2 : ℝ) * r18 +
      (1 / 2 : ℝ) * r19 +
      (1 / 2 : ℝ) * r20 +
      (1 / 2 : ℝ) * r21 +
      (1 / 2 : ℝ) * r22 +
      (1 / 2 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 / 2 : ℝ) * r25 +
      (13 / 8 : ℝ) * r26 +
      (-5 / 8 : ℝ) * r27 +
      (1 / 2 : ℝ) * r28 +
      (1 / 2 : ℝ) * r29
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_6 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : 0 ≤ (-a - 36 * w / 103 + 12 / 103))
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a + 2 * w))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (-5 * a / 16 - 5 * p / 8 - 5 * w / 64 + 397 / 2688) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (-11 * a / 3 + 37 / 84) (13 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (13 * a / 12) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (5 / 42) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (4 * a / 3) (2 * w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (2 * w) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := hL (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := hL (-13 * a / 6 + 37 / 84) (31 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (31 * a / 12) (-25 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (-25 * a / 12 + 37 / 84) (8 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (8 * a / 3) (2 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (2 * a + w) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-19 * a / 6 + 37 / 84) - (5 * a - 9 / 28)) = (-49 * a / 16 + 2 / 7) by ring] at r22
  have r23 := clipped_slope rows.monotone rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-11 * a / 3 + 37 / 84) - (a)) = (-7 * a / 12 + 37 / 672) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-7 * a / 12 + 37 / 672) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r23
  have r24 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r25 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r26 := rows.pure (-13 * a / 6 + 37 / 84) (37 / 84) (3 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r26
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r26
  have r27 := rows.pure (-13 * a / 6 + 37 / 84) (-a + 37 / 84) (4 * a + w)
    (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  simp only [windowMass] at r27
  rw [show (-13 * a / 6 + 37 / 84) - a = (-19 * a / 6 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r27
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (13 / 8 : ℝ) * r0 +
      (13 / 8 : ℝ) * r1 +
      (13 / 8 : ℝ) * r2 +
      (13 / 8 : ℝ) * r3 +
      (13 / 8 : ℝ) * r4 +
      (13 / 8 : ℝ) * r5 +
      (13 / 8 : ℝ) * r6 +
      (13 / 8 : ℝ) * r7 +
      (13 / 8 : ℝ) * r8 +
      (13 / 8 : ℝ) * r9 +
      (13 / 8 : ℝ) * r10 +
      (13 / 8 : ℝ) * r11 +
      (5 / 8 : ℝ) * r12 +
      (5 / 8 : ℝ) * r13 +
      (5 / 8 : ℝ) * r14 +
      (5 / 8 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (1 : ℝ) * r19 +
      (1 / 2 : ℝ) * r20 +
      (1 / 2 : ℝ) * r21 +
      (1 : ℝ) * r22 +
      (13 / 8 : ℝ) * r23 +
      (13 / 8 : ℝ) * r24 +
      (-5 / 8 : ℝ) * r25 +
      (1 / 2 : ℝ) * r26 +
      (1 / 2 : ℝ) * r27
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_7 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hD : T7.DenseBelow P (3 / 8) (2 * a))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (14100077 * a / 96399894 + 1504611 * w / 16066649 + 232518455 / 2699197032) +
      (20985 / 16066649) * max 0 (-43 * a / 4 + 1) +
      (24976 / 945097) * max 0 (6 * a - 47 / 84)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-6 * a - 5 * w + 1) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (19 * a / 4 + 2 * w - 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.lip (5 * a - 9 / 28) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 : P (-9 * a + 1) ≤ P (61 * a / 4 + 3 * w - 121 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 : P (7 * a / 4) ≤ P (61 * a / 4 + 3 * w - 121 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 : P (23 * a / 12) ≤ P (12 * a + w - 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 : P (61 * a / 4 + 3 * w - 121 / 84) ≤ P (-11 * a / 4 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 : P (-11 * a / 4 + 37 / 84) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 : P (12 * a + w - 1) ≤ P (2 * a) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 : P (a + 2 * w) ≤ P (23 * a / 4 + 2 * w - 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 : P (-2 * a + 37 / 84) ≤ P (11 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 : P (-8 * a + 1) ≤ P (-23 * a / 12 + 37 / 84) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 : P (89 * a / 12 + w - 37 / 84) ≤ P (41 * a / 12) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 : P (3 * a + w) ≤ P (-7 * a + 1) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 : P (-a + 37 / 84) ≤ P (15 * a / 4) := rows.monotone (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := rows.lip (55 * a / 12) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := rows.lip (-a / 12 + 37 / 84) (4 * a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := rows.lip (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r23 := clipped_slope rows.monotone rows.purity (19 * a / 4 + 2 * w - 37 / 84) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-13 * a / 4 + 37 / 84) - (19 * a / 4 + 2 * w - 37 / 84)) = (-a - w / 4 + 37 / 336) by ring] at r23
  rw [max_eq_right (show 0 ≤ (-a - w / 4 + 37 / 336) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r23
  have r24 := rows.clipped (55 * a / 6 + 3 * w - 37 / 42) (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (55 * a / 6 + 3 * w - 37 / 42) = (-73 * a / 6 - 3 * w + 37 / 28) by ring] at r24
  rw [max_eq_left (show (-73 * a / 6 - 3 * w + 37 / 28) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r24
  have r25 := rows.clipped (61 * a / 4 + 3 * w - 121 / 84) (-35 * a / 12 + 37 / 84)
  rw [show (-35 * a / 12 + 37 / 84) - (61 * a / 4 + 3 * w - 121 / 84) = (-109 * a / 6 - 3 * w + 79 / 42) by ring] at r25
  rw [max_eq_left (show (-109 * a / 6 - 3 * w + 79 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r25
  have r26 := rows.clipped (77 * a / 12 + w - 37 / 84) (a + 2 * w)
  rw [show (a + 2 * w) - (77 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r26
  rw [max_eq_right (show 0 ≤ (-65 * a / 12 + w + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r26
  have r27 := rows.clipped (11 * a / 4) (-8 * a + 1)
  rw [show (-8 * a + 1) - (11 * a / 4) = (-43 * a / 4 + 1) by ring] at r27
  have r28 := rows.clipped (89 * a / 12 + w - 37 / 84) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (89 * a / 12 + w - 37 / 84) = (-65 * a / 12 + w + 37 / 84) by ring] at r28
  rw [max_eq_right (show 0 ≤ (-65 * a / 12 + w + 37 / 84) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r28
  have r29 := rows.clipped (23 * a / 12) (55 * a / 6 + 3 * w - 37 / 42)
  rw [show (55 * a / 6 + 3 * w - 37 / 42) - (23 * a / 12) = (29 * a / 4 + 3 * w - 37 / 42) by ring] at r29
  rw [max_eq_left (show (29 * a / 4 + 3 * w - 37 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r29
  have r30 := rows.clipped (-9 * a / 4 + 37 / 84) (23 * a / 4 + 2 * w - 37 / 84)
  rw [show (23 * a / 4 + 2 * w - 37 / 84) - (-9 * a / 4 + 37 / 84) = (8 * a + 2 * w - 37 / 42) by ring] at r30
  rw [max_eq_left (show (8 * a + 2 * w - 37 / 42) ≤ 0 from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r30
  have r31 := rows.clipped (-7 * a + 1) (-a + 37 / 84)
  rw [show (-a + 37 / 84) - (-7 * a + 1) = (6 * a - 47 / 84) by ring] at r31
  have r32 := rows.clipped (-7 * a / 3 + 37 / 84) (77 * a / 12 + w - 37 / 84)
  rw [show (77 * a / 12 + w - 37 / 84) - (-7 * a / 3 + 37 / 84) = (35 * a / 4 + w - 37 / 42) by ring] at r32
  rw [max_eq_right (show 0 ≤ (35 * a / 4 + w - 37 / 42) from (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]))] at r32
  have r33 := rows.zero (-4 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r34 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r35 := rows.donor (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r36 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r37 := rows.growthTwo
  have hr38D0 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-23 * a / 12 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D1 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D2 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (29 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr38D3 : (if (2 * a) ≤ (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r38 := rows.denseThree hD ![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-23 * a / 12 + 37 / 84) + (-a + 37 / 84) + (29 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-23 * a / 12 + 37 / 84) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
        show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr38D0, hr38D1, hr38D2, hr38D3])
  rw [Fin.sum_univ_four] at r38
  simp only [windowMass,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-23 * a / 12 + 37 / 84) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (29 * a / 12) by rfl,
    show (![(-23 * a / 12 + 37 / 84), (-a + 37 / 84), (29 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r38
  rw [show (-23 * a / 12 + 37 / 84) - a = (-35 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (29 * a / 12) - a = (17 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r38
  have hr39D0 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr39D1 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr39D2 : (if (2 * a) ≤ (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + 2 * w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r39 := rows.denseThree hD ![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (37 / 84) + (2 * a + 2 * w) + (2 * a + 2 * w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
        show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr39D0, hr39D1, hr39D2])
  rw [Fin.sum_univ_three] at r39
  simp only [windowMass,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 0 = (37 / 84) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 1 = (2 * a + 2 * w) by rfl,
    show (![(37 / 84), (2 * a + 2 * w), (2 * a + 2 * w)] : Fin 3 → ℝ) 2 = (2 * a + 2 * w) by rfl] at r39
  rw [show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (2 * a + 2 * w) - a = (a + 2 * w) by ring] at r39
  have hr40D0 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr40D2 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr40D3 : (if (2 * a) ≤ (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (15 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r40 := rows.denseThree hD ![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (-3 * a + 37 / 84) + (-9 * a / 4 + 37 / 84) + (15 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr40D0, hr40D2, hr40D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r40
  simp only [windowMass,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-7 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (15 * a / 4)] : Fin 4 → ℝ) 3 = (15 * a / 4) by rfl] at r40
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (15 * a / 4) - a = (11 * a / 4) by ring] at r40
  have hr41D0 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D1 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D2 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (2 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr41D3 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r41 := rows.denseThree hD ![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (2 * a + w) + (2 * a + w) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr41D0, hr41D1, hr41D2, hr41D3])
  rw [Fin.sum_univ_four] at r41
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 1 = (2 * a + w) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 2 = (2 * a + w) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (2 * a + w), (2 * a + w), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r41
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (2 * a + w) - a = (a + w) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r41
  have hr42D0 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D1 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D2 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr42D3 : (if (2 * a) ≤ (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (3 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r42 := rows.denseThree hD ![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-9 * a / 4 + 37 / 84) + (11 * a / 4) + (11 * a / 4) + (3 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
        show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr42D0, hr42D1, hr42D2, hr42D3])
  rw [Fin.sum_univ_four] at r42
  simp only [windowMass,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 0 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 1 = (11 * a / 4) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 2 = (11 * a / 4) by rfl,
    show (![(-9 * a / 4 + 37 / 84), (11 * a / 4), (11 * a / 4), (3 * a + w)] : Fin 4 → ℝ) 3 = (3 * a + w) by rfl] at r42
  rw [show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring] at r42
  have hr43D0 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-8 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr43D2 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-9 * a / 4 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr43D3 : (if (2 * a) ≤ (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r43 := rows.denseThree hD ![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-8 * a + 1) + (-3 * a + 37 / 84) + (-9 * a / 4 + 37 / 84) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
        show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] using hbudget)
    (by simp only [Fin.sum_univ_four, hr43D0, hr43D2, hr43D3]; split_ifs <;> omega)
  rw [Fin.sum_univ_four] at r43
  simp only [windowMass,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 0 = (-8 * a + 1) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 1 = (-3 * a + 37 / 84) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 2 = (-9 * a / 4 + 37 / 84) by rfl,
    show (![(-8 * a + 1), (-3 * a + 37 / 84), (-9 * a / 4 + 37 / 84), (4 * a + w)] : Fin 4 → ℝ) 3 = (4 * a + w) by rfl] at r43
  rw [show (-8 * a + 1) - a = (-9 * a + 1) by ring,
    show (-3 * a + 37 / 84) - a = (-4 * a + 37 / 84) by ring,
    show (-9 * a / 4 + 37 / 84) - a = (-13 * a / 4 + 37 / 84) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r43
  have hr44D0 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (41 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr44D1 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (43 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr44D2 : (if (2 * a) ≤ (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (4 * a + w) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r44 := rows.denseThree hD ![(41 * a / 12), (43 * a / 12), (4 * a + w)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (41 * a / 12) + (43 * a / 12) + (4 * a + w) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (41 * a / 12) by rfl,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
        show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr44D0, hr44D1, hr44D2])
  rw [Fin.sum_univ_three] at r44
  simp only [windowMass,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 0 = (41 * a / 12) by rfl,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 1 = (43 * a / 12) by rfl,
    show (![(41 * a / 12), (43 * a / 12), (4 * a + w)] : Fin 3 → ℝ) 2 = (4 * a + w) by rfl] at r44
  rw [show (41 * a / 12) - a = (29 * a / 12) by ring,
    show (43 * a / 12) - a = (31 * a / 12) by ring,
    show (4 * a + w) - a = (3 * a + w) by ring] at r44
  have hr45D0 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a + 1) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D1 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D2 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (31 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr45D3 : (if (2 * a) ≤ (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (11 * a / 4) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r45 := rows.denseThree hD ![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a + 1) + (31 * a / 12) + (31 * a / 12) + (11 * a / 4) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_four,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
        show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_four, hr45D0, hr45D1, hr45D2, hr45D3])
  rw [Fin.sum_univ_four] at r45
  simp only [windowMass,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 0 = (-7 * a + 1) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 1 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 2 = (31 * a / 12) by rfl,
    show (![(-7 * a + 1), (31 * a / 12), (31 * a / 12), (11 * a / 4)] : Fin 4 → ℝ) 3 = (11 * a / 4) by rfl] at r45
  rw [show (-7 * a + 1) - a = (-8 * a + 1) by ring,
    show (31 * a / 12) - a = (19 * a / 12) by ring,
    show (11 * a / 4) - a = (7 * a / 4) by ring] at r45
  have hr46D0 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-7 * a / 3 + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr46D1 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr46D2 : (if (2 * a) ≤ (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (55 * a / 12) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r46 := rows.denseThree hD ![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-7 * a / 3 + 37 / 84) + (37 / 84) + (55 * a / 12) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
        show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr46D0, hr46D1, hr46D2])
  rw [Fin.sum_univ_three] at r46
  simp only [windowMass,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 0 = (-7 * a / 3 + 37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 1 = (37 / 84) by rfl,
    show (![(-7 * a / 3 + 37 / 84), (37 / 84), (55 * a / 12)] : Fin 3 → ℝ) 2 = (55 * a / 12) by rfl] at r46
  rw [show (-7 * a / 3 + 37 / 84) - a = (-10 * a / 3 + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (55 * a / 12) - a = (43 * a / 12) by ring] at r46
  have hr47D0 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr47D1 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr47D2 : (if (2 * a) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r47 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr47D0, hr47D1, hr47D2])
  rw [Fin.sum_univ_three] at r47
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r47
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r47
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (4413800 / 16066649 : ℝ) * r0 +
      (4413800 / 16066649 : ℝ) * r1 +
      (1866248 / 16066649 : ℝ) * r2 +
      (149856 / 945097 : ℝ) * r3 +
      (933124 / 16066649 : ℝ) * r4 +
      (933124 / 16066649 : ℝ) * r5 +
      (933124 / 16066649 : ℝ) * r6 +
      (933124 / 16066649 : ℝ) * r7 +
      (361637 / 16066649 : ℝ) * r8 +
      (1803293 / 16066649 : ℝ) * r9 +
      (382622 / 16066649 : ℝ) * r10 +
      (3098054 / 16066649 : ℝ) * r11 +
      (3098054 / 16066649 : ℝ) * r12 +
      (382622 / 16066649 : ℝ) * r13 +
      (1614428 / 16066649 : ℝ) * r14 +
      (933124 / 16066649 : ℝ) * r15 +
      (933124 / 16066649 : ℝ) * r16 +
      (933124 / 16066649 : ℝ) * r17 +
      (891154 / 16066649 : ℝ) * r18 +
      (49952 / 945097 : ℝ) * r19 +
      (933124 / 16066649 : ℝ) * r20 +
      (933124 / 16066649 : ℝ) * r21 +
      (2227885 / 16066649 : ℝ) * r22 +
      (149856 / 945097 : ℝ) * r23 +
      (382622 / 16066649 : ℝ) * r24 +
      (933124 / 16066649 : ℝ) * r25 +
      (933124 / 16066649 : ℝ) * r26 +
      (20985 / 16066649 : ℝ) * r27 +
      (933124 / 16066649 : ℝ) * r28 +
      (382622 / 16066649 : ℝ) * r29 +
      (1614428 / 16066649 : ℝ) * r30 +
      (24976 / 945097 : ℝ) * r31 +
      (933124 / 16066649 : ℝ) * r32 +
      (1210821 / 16066649 : ℝ) * r33 +
      (4413800 / 16066649 : ℝ) * r34 +
      (403607 / 16066649 : ℝ) * r35 +
      (10038421 / 16066649 : ℝ) * r36 +
      (3480676 / 16066649 : ℝ) * r37 +
      (933124 / 16066649 : ℝ) * r38 +
      (74928 / 945097 : ℝ) * r39 +
      (49952 / 945097 : ℝ) * r40 +
      (403607 / 32133298 : ℝ) * r41 +
      (403607 / 32133298 : ℝ) * r42 +
      (361637 / 16066649 : ℝ) * r43 +
      (933124 / 16066649 : ℝ) * r44 +
      (466562 / 16066649 : ℝ) * r45 +
      (933124 / 16066649 : ℝ) * r46 +
      (11631864 / 16066649 : ℝ) * r47
  exact hbound.trans hcost

set_option maxHeartbeats 1000000 in
theorem left_five_leaf_8 (rows : O2LeftRows P a p w)
    (hlo : 93 / 1000 ≤ a) (hhi : a ≤ 187 / 2000) (gates : O2LeftGates 5 a p w)
    (_hc0 : 0 ≤ (-a - w / 10 + 1 / 10))
    (_hc1 : 0 ≤ (-2 * a / 3 + w))
    (_hc2 : 0 ≤ (a + 3 * w / 16 - 47 / 448))
    (_hc3 : (-a - 36 * w / 103 + 12 / 103) ≤ 0)
    (hL : T7.SlopeUpTo P (3 / 8) (2 * a))
    (hD : T7.DenseBelow P (3 / 8) (2 * a + w / 2))
    : P (37 / 84) ≤ 3 / 28 := by
  rcases gates with ⟨hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass⟩
  norm_num at hspan₁ hspan₂ hblock
  let cost : ℝ := (44521 * a / 33500 - 3237 * w / 6700 + 26051 / 1876000) +
      (6474 / 8375) * max 0 (29 * a / 96 + 5 * w / 8 - 47 / 672) +
      (1) * max 0 (-49 * a / 16 + 2 / 7)
  have hcost : cost ≤ 3 / 28 := by
    dsimp only [cost]
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.purity (a) (-9 * a - w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r1 := rows.purity (-9 * a - w + 1) (-11 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r2 := rows.purity (-11 * a / 3 + 37 / 84) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r3 := rows.purity (-6 * a - 5 * w + 1) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r4 := rows.purity (-43 * a / 12 + 37 / 84) (7 * a / 6) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r5 := rows.purity (7 * a / 6) (-7 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r6 := rows.purity (-7 * a / 2 + 37 / 84) (5 * a / 4) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r7 := rows.purity (5 * a / 4) (5 / 42) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r8 := rows.purity (5 / 42) (-8 * a - 2 * w + 1) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r9 := rows.purity (-8 * a - 2 * w + 1) (-41 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r10 := rows.purity (-41 * a / 12 + 37 / 84) (4 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r11 := rows.purity (4 * a / 3) (a + w / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r12 := rows.purity (a + w / 2) (-10 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r13 := rows.purity (-10 * a / 3 + 37 / 84) (17 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r14 := rows.purity (17 * a / 12) (-13 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r15 := rows.purity (-13 * a / 4 + 37 / 84) (3 * a / 2) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r16 := rows.purity (3 * a / 2) (5 * a - 9 / 28) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r17 := hL (-19 * a / 6 + 37 / 84) (19 * a / 12) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r18 := hL (19 * a / 12) (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r19 := hL (-37 * a / 12 + 37 / 84) (5 * a / 3) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r20 := hL (5 * a / 3) (a + w) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r21 := hL (a + w) (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have r22 := clipped_slope rows.monotone rows.purity (-6 * a - 5 * w + 1) (-43 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (1 / 8) * ((-43 * a / 12 + 37 / 84) - (-6 * a - 5 * w + 1)) = (29 * a / 96 + 5 * w / 8 - 47 / 672) by ring] at r22
  have r23 := clipped_slope rows.monotone hL (5 * a - 9 / 28) (-19 * a / 6 + 37 / 84) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3]) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  rw [show (3 / 8) * ((-19 * a / 6 + 37 / 84) - (5 * a - 9 / 28)) = (-49 * a / 16 + 2 / 7) by ring] at r23
  have r24 := rows.zero (a) (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
  have hr25D0 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-2 * a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr25D1 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (-a + 37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have hr25D2 : (if (2 * a + w / 2) ≤ (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 then 1 else 0 : ℕ) = 1 := by
    have h : ((2 * a + w / 2) : ℝ) ≤ (37 / 84) := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    exact ite_eq_left h
  have r25 := rows.denseThree hD ![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)]
    (by intro i; fin_cases i <;> simp <;> linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
    (by
      have hbudget : (-2 * a + 37 / 84) + (-a + 37 / 84) + (37 / 84) ≤ 1 + a := (by linarith only [hlo, hhi, hfloor, hhinge, hspan₁, hspan₂, hwidth, hblock, hKR, hdensity, hmass, _hc0, _hc1, _hc2, _hc3])
      simpa only [Fin.sum_univ_three,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
        show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] using hbudget)
    (by norm_num only [Fin.sum_univ_three, hr25D0, hr25D1, hr25D2])
  rw [Fin.sum_univ_three] at r25
  simp only [windowMass,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 0 = (-2 * a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 1 = (-a + 37 / 84) by rfl,
    show (![(-2 * a + 37 / 84), (-a + 37 / 84), (37 / 84)] : Fin 3 → ℝ) 2 = (37 / 84) by rfl] at r25
  rw [show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r25
  have hbound : P (37 / 84) ≤ cost := by
    dsimp only [cost]
    linear_combination (1 : ℝ) * r0 +
      (1 : ℝ) * r1 +
      (1 : ℝ) * r2 +
      (1901 / 8375 : ℝ) * r3 +
      (6474 / 8375 : ℝ) * r4 +
      (1 : ℝ) * r5 +
      (1 : ℝ) * r6 +
      (1 : ℝ) * r7 +
      (1 : ℝ) * r8 +
      (1 : ℝ) * r9 +
      (1 : ℝ) * r10 +
      (1 : ℝ) * r11 +
      (1 : ℝ) * r12 +
      (1 : ℝ) * r13 +
      (1 : ℝ) * r14 +
      (1 : ℝ) * r15 +
      (1 : ℝ) * r16 +
      (1 : ℝ) * r17 +
      (1 : ℝ) * r18 +
      (1 : ℝ) * r19 +
      (1 : ℝ) * r20 +
      (1 : ℝ) * r21 +
      (6474 / 8375 : ℝ) * r22 +
      (1 : ℝ) * r23 +
      (1 : ℝ) * r24 +
      (1 : ℝ) * r25
  exact hbound.trans hcost

end O2LeftFiveCertificatesCell02

end Erdos361.Row6
