module

public import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The seven parameter-one certificates on O2

The ninth and
tenth Lev blocks give all the constraints needed for the affine row gates and the bounds.
-/

@[expose] public section

namespace Erdos361.Row6

variable {P : ℝ → ℝ} {a p w : ℝ}

private theorem unit_cell_1 (rows : O2UnitRows P a p w)
    (hlo : 197 / 2000 ≤ a) (hhi : a ≤ 199 / 2000) (_hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r1 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r2 := rows.site (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-7 * a - 2 * p - 5 * w + 1) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r3 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-7 * a - 2 * p - 5 * w + 1) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r4 := rows.empty 5 2 (-7 * a - 2 * p - 5 * w + 1) (-5 * a / 2 - p - w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r5 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (41 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r6 := rows.empty 3 2 (41 * a / 12) (-a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r7 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r8 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r9 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r9
  have r10 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r10
  have r11 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r11
  have hbound : P (37 / 84) ≤ (-5 * a / 9 + 5 * p / 9 - 5 * w / 9 + 41 / 252) := by
    linear_combination (1 / 2 : ℝ) * r0 +
      r1 +
      (1 / 9 : ℝ) * r2 +
      (8 / 9 : ℝ) * r3 +
      r4 +
      r5 +
      r6 +
      (1 / 2 : ℝ) * r7 +
      (1 / 2 : ℝ) * r8 +
      (5 / 18 : ℝ) * r9 +
      (1 / 6 : ℝ) * r10 +
      (1 / 2 : ℝ) * r11
  exact hbound.trans (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])

set_option maxHeartbeats 1000000 in
private theorem unit_cell_2 (rows : O2UnitRows P a p w)
    (hlo : 199 / 2000 ≤ a) (hhi : a ≤ 1 / 10) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.empty 7 2 (-3 * a + 37 / 84) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r1 := rows.empty 4 4 (-7 * a / 2 + p - w + 1 / 2) (-a + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r2 := rows.empty 8 1 (-a + p / 2 - w / 2 + 1 / 4) (3 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r3 := rows.empty 8 1 (3 * a / 2) (-2 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r4 := rows.empty 5 3 (-2 * a / 5 - 2 * p / 5 + 1 / 5) (-17 * a / 6 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r5 := rows.empty 5 3 (-17 * a / 6 + 37 / 84) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r6 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r7 := rows.empty 8 1 (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (5 * a / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r8 := rows.empty 8 1 (5 * a / 3) (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r9 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r10 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (11 * a / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r11 := rows.empty 6 2 (11 * a / 6) (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r12 := rows.empty 4 3 (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (-8 * a + 2 * p - 2 * w + 1) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r13 := rows.empty 4 3 (-8 * a + 2 * p - 2 * w + 1) (-3 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r14 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r15 := rows.empty 2 4 (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r16 := rows.site (-a / 2 + p / 2 - w / 2 + 1 / 4) (2 * p / 5 - 2 * w / 5 + 1 / 5) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r17 := rows.site (2 * p / 5 - 2 * w / 5 + 1 / 5) (a / 3 + p / 3 - w / 3 + 1 / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r18 := rows.site (a / 3 + p / 3 - w / 3 + 1 / 6) (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r19 := rows.site (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r20 := rows.site (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (2 * a) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r21 := rows.site (2 * a) (25 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r22 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r23 := rows.site (25 * a / 12) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r24 := rows.monotone (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r25 := rows.site (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r26 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r27 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a / 2 + 47 / 168) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r28 := rows.empty 3 3 (-a / 2 + 47 / 168) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r29 := rows.empty 5 2 (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r30 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (7 * a / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r31 := rows.empty 5 2 (7 * a / 3) (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r32 := rows.site (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-5 * a / 2 - p - w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r33 := rows.empty 5 2 (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-5 * a / 2 - p - w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r34 := rows.empty 5 2 (-5 * a / 2 - p - w / 2 + 1 / 2) (2 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r35 := rows.empty 5 2 (2 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (29 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r36 := rows.empty 5 2 (29 * a / 12) (-5 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r37 := rows.empty 7 1 (-5 * a / 2 + p - w + 1 / 2) (p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r38 := rows.empty 7 1 (p / 2 - w / 2 + 1 / 4) (5 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r39 := rows.empty 7 1 (5 * a / 2) (3 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r40 := rows.empty 7 1 (3 * a / 5 - 2 * p / 5 + 1 / 5) (31 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r41 := rows.empty 7 1 (31 * a / 12) (-2 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r42 := rows.empty 7 1 (-2 * a / 3 - 2 * p / 3 + 1 / 3) (-7 * a / 4 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r43 := rows.empty 7 1 (-7 * a / 4 + 37 / 84) (a / 4 - p / 2 - w / 4 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r44 := rows.empty 7 1 (a / 4 - p / 2 - w / 4 + 1 / 4) (a / 4 + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r45 := rows.empty 7 1 (a / 4 + p / 2 - w / 2 + 1 / 4) (11 * a / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r46 := rows.empty 7 1 (11 * a / 4) (-2 * a - p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r47 := rows.empty 4 2 (-2 * a - p - w + 1 / 2) (-a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r48 := rows.empty 4 2 (-a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (-3 * a / 2 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r49 := rows.empty 4 2 (-3 * a / 2 + 37 / 84) (-2 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r50 := rows.site (-2 * a + p - w + 1 / 2) (-a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r51 := rows.site (-a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (a / 2 + p / 2 - w / 2 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r52 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (3 * a) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r53 := rows.site (3 * a) (-4 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r54 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r55 := rows.site (-4 * a / 3 + 37 / 84) (3 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r56 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (41 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r57 := rows.monotone (-a + 37 / 84) (-3 * a / 2 + p - w + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r58 := rows.empty 3 2 (41 * a / 12) (-3 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r59 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r60 := rows.site (4 * a + w) (25 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r61 := rows.site (25 * a / 6) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r62 := rows.site (3 * a + 5 / 42) (-a / 6 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r63 := rows.site (-a / 6 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r64 := rows.site (3 * a / 2 + 47 / 168) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r65 := rows.site (-a / 12 + 37 / 84) (-a / 2 - p - w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r66 := rows.site (-a / 2 - p - w / 2 + 1 / 2) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r67 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r68 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r69 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r70 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r70
  have r71 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (4 * a - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r71
  have r72 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a - 2 * p + 2 * w) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (3 * a - 2 * p + 2 * w) - a = (2 * a - 2 * p + 2 * w) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r72
  have hbound : P (37 / 84) ≤ (-175 * a / 114 + 35 * p / 114 - 35 * w / 114 + 104 / 399) := by
    linear_combination (4 / 19 : ℝ) * r0 +
      (4 / 19 : ℝ) * r1 +
      (4 / 19 : ℝ) * r2 +
      (4 / 19 : ℝ) * r3 +
      (4 / 19 : ℝ) * r4 +
      (4 / 19 : ℝ) * r5 +
      (4 / 19 : ℝ) * r6 +
      (4 / 19 : ℝ) * r7 +
      (4 / 19 : ℝ) * r8 +
      (4 / 19 : ℝ) * r9 +
      (4 / 19 : ℝ) * r10 +
      (4 / 19 : ℝ) * r11 +
      (4 / 19 : ℝ) * r12 +
      (4 / 19 : ℝ) * r13 +
      (4 / 19 : ℝ) * r14 +
      (4 / 19 : ℝ) * r15 +
      (4 / 19 : ℝ) * r16 +
      (4 / 19 : ℝ) * r17 +
      (4 / 19 : ℝ) * r18 +
      (4 / 19 : ℝ) * r19 +
      (4 / 19 : ℝ) * r20 +
      (4 / 19 : ℝ) * r21 +
      (4 / 19 : ℝ) * r22 +
      (4 / 19 : ℝ) * r23 +
      (35 / 152 : ℝ) * r24 +
      (3 / 152 : ℝ) * r25 +
      (7 / 19 : ℝ) * r26 +
      (15 / 19 : ℝ) * r27 +
      (15 / 19 : ℝ) * r28 +
      (15 / 19 : ℝ) * r29 +
      (15 / 19 : ℝ) * r30 +
      (15 / 19 : ℝ) * r31 +
      (85 / 228 : ℝ) * r32 +
      (5 / 12 : ℝ) * r33 +
      (1 / 19 : ℝ) * r34 +
      (1 / 19 : ℝ) * r35 +
      (1 / 19 : ℝ) * r36 +
      (1 / 19 : ℝ) * r37 +
      (1 / 19 : ℝ) * r38 +
      (1 / 19 : ℝ) * r39 +
      (1 / 19 : ℝ) * r40 +
      (1 / 19 : ℝ) * r41 +
      (1 / 19 : ℝ) * r42 +
      (1 / 19 : ℝ) * r43 +
      (1 / 19 : ℝ) * r44 +
      (1 / 19 : ℝ) * r45 +
      (1 / 19 : ℝ) * r46 +
      (1 / 19 : ℝ) * r47 +
      (1 / 19 : ℝ) * r48 +
      (1 / 19 : ℝ) * r49 +
      (1 / 19 : ℝ) * r50 +
      (1 / 19 : ℝ) * r51 +
      (1 / 19 : ℝ) * r52 +
      (1 / 19 : ℝ) * r53 +
      (1 / 19 : ℝ) * r54 +
      (1 / 19 : ℝ) * r55 +
      (14 / 19 : ℝ) * r56 +
      (14 / 19 : ℝ) * r57 +
      (14 / 19 : ℝ) * r58 +
      (5 / 19 : ℝ) * r59 +
      (5 / 19 : ℝ) * r60 +
      (5 / 19 : ℝ) * r61 +
      (5 / 19 : ℝ) * r62 +
      (5 / 19 : ℝ) * r63 +
      (5 / 19 : ℝ) * r64 +
      (5 / 19 : ℝ) * r65 +
      (5 / 19 : ℝ) * r66 +
      (7 / 19 : ℝ) * r67 +
      (8 / 19 : ℝ) * r68 +
      (4 / 19 : ℝ) * r69 +
      (7 / 19 : ℝ) * r70 +
      (5 / 19 : ℝ) * r71 +
      (4 / 19 : ℝ) * r72
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])

set_option maxHeartbeats 1000000 in
private theorem unit_cell_3 (rows : O2UnitRows P a p w)
    (hlo : 1 / 10 ≤ a) (hhi : a ≤ 201 / 2000) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.empty 7 2 (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 7 2 (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (17 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.monotone (-a - p / 2 - w / 2 + 1 / 4) (-7 * a / 2 + p - w + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.empty 8 1 (-a - p / 2 - w / 2 + 1 / 4) (-35 * a / 12 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 7 2 (17 * a / 12) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 8 1 (-35 * a / 12 + 37 / 84) (3 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 8 1 (3 * a / 2) (-2 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 5 3 (-2 * a / 5 - 2 * p / 5 + 1 / 5) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 8 1 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-11 * a / 4 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 8 1 (-11 * a / 4 + 37 / 84) (5 * a / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.empty 8 1 (5 * a / 3) (-3 * a / 4 + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.monotone (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-8 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (-3 * a - p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.monotone (-8 * a / 3 + 37 / 84) (7 * a / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.empty 8 1 (-3 * a / 4 + p / 2 - w / 2 + 1 / 4) (7 * a / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.empty 6 2 (-3 * a - p - w + 1 / 2) (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.empty 4 3 (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (23 * a / 12) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 4 3 (23 * a / 12) (-3 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.site (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (-a / 2 + p / 2 - w / 2 + 1 / 4) (2 * p / 5 - 2 * w / 5 + 1 / 5) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.site (2 * p / 5 - 2 * w / 5 + 1 / 5) (a / 3 + p / 3 - w / 3 + 1 / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.site (a / 3 + p / 3 - w / 3 + 1 / 6) (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.site (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.site (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (2 * a) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.site (2 * a) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r27 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.site (-7 * a / 3 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r29 := rows.site (25 * a / 12) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r30 := rows.full 2 (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r33 := rows.empty 3 3 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r34 := rows.empty 5 2 (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r35 := rows.site (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r36 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r37 := rows.empty 5 2 (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-2 * a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r38 := rows.monotone (-5 * a / 2 - p - w / 2 + 1 / 2) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r39 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r40 := rows.full 3 (3 * a + w) (-5 * a / 4 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r41 := rows.full 3 (-5 * a / 4 + 37 / 84) (19 * a / 6) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r42 := rows.full 3 (19 * a / 6) (2 * a + 5 / 42) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r43 := rows.full 3 (2 * a + 5 / 42) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r44 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r45 := rows.site (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r46 := rows.monotone (2 * p / 3 - 2 * w / 3 + 1 / 3) (10 * a / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r47 := rows.monotone (10 * a / 3) (-a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r48 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (-a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r49 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r50 := rows.site (4 * a + w) (-a / 4 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r51 := rows.site (-a / 4 + 37 / 84) (25 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r52 := rows.site (25 * a / 6) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r53 := rows.site (3 * a + 5 / 42) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r54 := rows.site (4 * a + 2 * p + w) (13 * a / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r55 := rows.site (13 * a / 3) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r56 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r57 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r58 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r58
  have r59 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (4 * a - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r59
  have r60 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a - 2 * p + 2 * w) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (3 * a - 2 * p + 2 * w) - a = (2 * a - 2 * p + 2 * w) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r60
  have hbound : P (37 / 84) ≤ (-25 * a / 49 + 31 / 196) := by
    linear_combination (3 / 14 : ℝ) * r0 +
      (3 / 14 : ℝ) * r1 +
      (3 / 14 : ℝ) * r2 +
      (3 / 14 : ℝ) * r3 +
      (3 / 14 : ℝ) * r4 +
      (3 / 14 : ℝ) * r5 +
      (3 / 14 : ℝ) * r6 +
      (3 / 14 : ℝ) * r7 +
      (3 / 14 : ℝ) * r8 +
      (3 / 14 : ℝ) * r9 +
      (3 / 14 : ℝ) * r10 +
      (3 / 14 : ℝ) * r11 +
      (3 / 14 : ℝ) * r12 +
      (3 / 14 : ℝ) * r13 +
      (3 / 14 : ℝ) * r14 +
      (3 / 14 : ℝ) * r15 +
      (3 / 14 : ℝ) * r16 +
      (3 / 14 : ℝ) * r17 +
      (3 / 14 : ℝ) * r18 +
      (3 / 14 : ℝ) * r19 +
      (3 / 14 : ℝ) * r20 +
      (3 / 14 : ℝ) * r21 +
      (3 / 14 : ℝ) * r22 +
      (3 / 14 : ℝ) * r23 +
      (3 / 14 : ℝ) * r24 +
      (3 / 14 : ℝ) * r25 +
      (3 / 14 : ℝ) * r26 +
      (3 / 14 : ℝ) * r27 +
      (3 / 14 : ℝ) * r28 +
      (3 / 14 : ℝ) * r29 +
      (3 / 14 : ℝ) * r30 +
      (5 / 14 : ℝ) * r31 +
      (11 / 14 : ℝ) * r32 +
      (11 / 14 : ℝ) * r33 +
      (11 / 14 : ℝ) * r34 +
      (30 / 49 : ℝ) * r35 +
      (17 / 98 : ℝ) * r36 +
      (11 / 14 : ℝ) * r37 +
      (11 / 14 : ℝ) * r38 +
      (1 / 14 : ℝ) * r39 +
      (1 / 14 : ℝ) * r40 +
      (1 / 14 : ℝ) * r41 +
      (1 / 14 : ℝ) * r42 +
      (1 / 14 : ℝ) * r43 +
      (9 / 98 : ℝ) * r44 +
      (1 / 49 : ℝ) * r45 +
      (1 / 14 : ℝ) * r46 +
      (1 / 14 : ℝ) * r47 +
      (11 / 14 : ℝ) * r48 +
      (2 / 7 : ℝ) * r49 +
      (2 / 7 : ℝ) * r50 +
      (2 / 7 : ℝ) * r51 +
      (2 / 7 : ℝ) * r52 +
      (2 / 7 : ℝ) * r53 +
      (2 / 7 : ℝ) * r54 +
      (2 / 7 : ℝ) * r55 +
      (5 / 14 : ℝ) * r56 +
      (9 / 14 : ℝ) * r57 +
      (5 / 14 : ℝ) * r58 +
      (2 / 7 : ℝ) * r59 +
      (3 / 14 : ℝ) * r60
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])

set_option maxHeartbeats 1000000 in
private theorem unit_cell_4 (rows : O2UnitRows P a p w)
    (hlo : 201 / 2000 ≤ a) (hhi : a ≤ 51 / 500) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.empty 7 2 (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (4 * a / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 7 2 (4 * a / 3) (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.empty 7 2 (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.empty 8 1 (-7 * a / 2 + p - w + 1 / 2) (-a + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 8 1 (-a + p / 2 - w / 2 + 1 / 4) (-17 * a / 6 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 8 1 (-17 * a / 6 + 37 / 84) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 8 1 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-11 * a / 4 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 8 1 (-11 * a / 4 + 37 / 84) (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (-3 * a - p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.empty 6 2 (-3 * a - p - w + 1 / 2) (-5 * a / 2 + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 6 2 (-5 * a / 2 + 37 / 84) (-3 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.site (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-5 * a / 2 - p - w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.site (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (-2 * a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (-4 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.site (-4 * a / 3 + 37 / 84) (3 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.site (3 * a + w) (19 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.site (19 * a / 6) (2 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.monotone (-a + 37 / 84) (-3 * a / 2 + p - w + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r27 := rows.site (3 * a + 5 / 42) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r29 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r30 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.donor (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r32
  have r33 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r33
  have r34 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r34
  have r35 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (a / 2 + p / 2 - w / 2 + 1 / 4) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) - a = (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) by ring,
    show (a / 2 + p / 2 - w / 2 + 1 / 4) - a = (-a / 2 + p / 2 - w / 2 + 1 / 4) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r35
  have hbound : P (37 / 84) ≤ (-145 * a / 252 + 13 * p / 28 - 13 * w / 28 + 1163 / 7056) := by
    linear_combination (3 / 14 : ℝ) * r0 +
      (3 / 14 : ℝ) * r1 +
      (3 / 14 : ℝ) * r2 +
      (3 / 14 : ℝ) * r3 +
      (3 / 14 : ℝ) * r4 +
      (3 / 14 : ℝ) * r5 +
      (3 / 14 : ℝ) * r6 +
      (3 / 14 : ℝ) * r7 +
      (3 / 14 : ℝ) * r8 +
      (3 / 14 : ℝ) * r9 +
      (3 / 14 : ℝ) * r10 +
      (3 / 14 : ℝ) * r11 +
      (3 / 14 : ℝ) * r12 +
      (3 / 14 : ℝ) * r13 +
      (9 / 28 : ℝ) * r14 +
      (19 / 42 : ℝ) * r15 +
      (1 / 12 : ℝ) * r16 +
      (19 / 42 : ℝ) * r17 +
      (3 / 14 : ℝ) * r18 +
      (1 / 12 : ℝ) * r19 +
      (15 / 28 : ℝ) * r20 +
      (3 / 14 : ℝ) * r21 +
      (3 / 14 : ℝ) * r22 +
      (3 / 14 : ℝ) * r23 +
      (3 / 14 : ℝ) * r24 +
      (3 / 14 : ℝ) * r25 +
      (3 / 14 : ℝ) * r26 +
      (1 / 4 : ℝ) * r27 +
      (1 / 4 : ℝ) * r28 +
      (5 / 14 : ℝ) * r29 +
      (3 / 14 : ℝ) * r30 +
      (3 / 7 : ℝ) * r31 +
      (5 / 14 : ℝ) * r32 +
      (1 / 28 : ℝ) * r33 +
      (1 / 4 : ℝ) * r34 +
      (3 / 14 : ℝ) * r35
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])

set_option maxHeartbeats 1000000 in
private theorem unit_cell_5 (rows : O2UnitRows P a p w)
    (hlo : 51 / 500 ≤ a) (hhi : a ≤ 13 / 125) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.empty 7 2 (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (-a / 3 - p / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 2 6 (-a / 3 - p / 3 + 1 / 6) (-a / 3 + p / 3 - w / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.empty 7 2 (-a / 3 + p / 3 - w / 3 + 1 / 6) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.site (-7 * a / 2 + p - w + 1 / 2) (17 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 8 1 (17 * a / 12) (-5 * a / 3 - 2 * p / 3 - w + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 - w + 1 / 3) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 8 1 (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-8 * a + 2 * p - 2 * w + 1) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.site (-8 * a + 2 * p - 2 * w + 1) (-5 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 6 2 (-5 * a / 2 + 37 / 84) (-3 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.site (-3 * a + p - w + 1 / 2) (-a / 2 - p / 2 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 2 4 (-a / 2 - p / 2 + 1 / 4) (-a / 2 + p / 2 - w / 2 + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num)
  have r15 := rows.monotone (2 * a + 2 * p) (2 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.monotone (2 * a + 2 * p + w) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.monotone (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (2 * a / 3 - p / 3 + 1 / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-2 * a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 - p / 3 + 1 / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.monotone (-5 * a / 2 - p - w / 2 + 1 / 2) (-5 * a / 2 + p - w + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.empty 5 2 (2 * a / 3 - p / 3 + 1 / 6) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (-5 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (3 * a) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.site (3 * a) (37 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r27 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r29 := rows.site (37 * a / 12) (3 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r30 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.monotone (2 * p / 3 - 2 * w / 3 + 1 / 3) (-3 * a / 2 - p - w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r33 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r34 := rows.site (4 * a + w) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r35 := rows.site (3 * a + 5 / 42) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r36 := rows.site (4 * a + 2 * p + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r37 := rows.site (-a / 12 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r38 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r39 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r40 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r41 := rows.donor (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r42 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r42
  have r43 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (4 * a - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r43
  have r44 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r44
  have r45 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r45
  have r46 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (a / 2 + p / 2 - w / 2 + 1 / 4) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) - a = (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) by ring,
    show (a / 2 + p / 2 - w / 2 + 1 / 4) - a = (-a / 2 + p / 2 - w / 2 + 1 / 4) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r46
  have r47 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r47
  have hbound : P (37 / 84) ≤ (-2593 * a / 40182 - 2593 * p / 40182 + 63743 / 562548) := by
    linear_combination (144 / 6697 : ℝ) * r0 +
      (144 / 6697 : ℝ) * r1 +
      (144 / 6697 : ℝ) * r2 +
      (144 / 6697 : ℝ) * r3 +
      (144 / 6697 : ℝ) * r4 +
      (144 / 6697 : ℝ) * r5 +
      (144 / 6697 : ℝ) * r6 +
      (144 / 6697 : ℝ) * r7 +
      (144 / 6697 : ℝ) * r8 +
      (144 / 6697 : ℝ) * r9 +
      (144 / 6697 : ℝ) * r10 +
      (144 / 6697 : ℝ) * r11 +
      (1013 / 13394 : ℝ) * r12 +
      (1013 / 13394 : ℝ) * r13 +
      (1013 / 13394 : ℝ) * r14 +
      (1013 / 13394 : ℝ) * r15 +
      (1013 / 13394 : ℝ) * r16 +
      (2207 / 6697 : ℝ) * r17 +
      (2853 / 6697 : ℝ) * r18 +
      (1696 / 6697 : ℝ) * r19 +
      (4047 / 6697 : ℝ) * r20 +
      (4693 / 13394 : ℝ) * r21 +
      (1301 / 13394 : ℝ) * r22 +
      (1301 / 13394 : ℝ) * r23 +
      (1301 / 13394 : ℝ) * r24 +
      (144 / 6697 : ℝ) * r25 +
      (1301 / 13394 : ℝ) * r26 +
      (1301 / 6697 : ℝ) * r27 +
      (1301 / 6697 : ℝ) * r28 +
      (1301 / 13394 : ℝ) * r29 +
      (1301 / 6697 : ℝ) * r30 +
      (1301 / 13394 : ℝ) * r31 +
      (1301 / 13394 : ℝ) * r32 +
      (1301 / 6697 : ℝ) * r33 +
      (1301 / 6697 : ℝ) * r34 +
      (1349 / 6697 : ℝ) * r35 +
      (1301 / 6697 : ℝ) * r36 +
      (1349 / 6697 : ℝ) * r37 +
      (1349 / 6697 : ℝ) * r38 +
      (1349 / 6697 : ℝ) * r39 +
      (5060 / 6697 : ℝ) * r40 +
      (288 / 6697 : ℝ) * r41 +
      (1349 / 6697 : ℝ) * r42 +
      (1301 / 6697 : ℝ) * r43 +
      (1349 / 6697 : ℝ) * r44 +
      (1349 / 6697 : ℝ) * r45 +
      (144 / 6697 : ℝ) * r46 +
      (1013 / 13394 : ℝ) * r47
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])

private theorem unit_cell_6 (rows : O2UnitRows P a p w)
    (hlo : 13 / 125 ≤ a) (hhi : a ≤ 53 / 500) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num)
  have r3 := rows.monotone (2 * a + 2 * p) (a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-5 * a / 2 - p - w / 2 + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.monotone (-2 * a + 37 / 84) (-5 * a / 2 + p - w + 1 / 2) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 5 2 (-5 * a / 2 - p - w / 2 + 1 / 2) (-5 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.monotone (3 * a) (3 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.site (3 * a + 2 * p) (2 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (4 * a) (4 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.site (4 * a + w) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.site (4 * a + 2 * p + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.site (3 * a + 5 / 42) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r24
  have r25 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r25
  have r26 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r26
  have r27 := rows.four (a + 5 / 42) (-2 * a + 37 / 84) (-2 * a + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r27
  have r28 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r28
  have r29 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a + 37 / 84) (3 * a) (2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (2 * p / 3 - 2 * w / 3 + 1 / 3) - a = (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) by ring] at r29
  have hbound : P (37 / 84) ≤ (-37 * a / 40 + p / 15 - w / 15 + 1 / 5) := by
    linear_combination (1 / 8 : ℝ) * r0 +
      (1 / 8 : ℝ) * r1 +
      (1 / 8 : ℝ) * r2 +
      (1 / 8 : ℝ) * r3 +
      (1 / 4 : ℝ) * r4 +
      (1 / 8 : ℝ) * r5 +
      (1 / 4 : ℝ) * r6 +
      (1 / 4 : ℝ) * r7 +
      (1 / 4 : ℝ) * r8 +
      (1 / 20 : ℝ) * r9 +
      (1 / 20 : ℝ) * r10 +
      (1 / 20 : ℝ) * r11 +
      (1 / 8 : ℝ) * r12 +
      (3 / 40 : ℝ) * r13 +
      (1 / 8 : ℝ) * r14 +
      (7 / 40 : ℝ) * r15 +
      (7 / 40 : ℝ) * r16 +
      (7 / 40 : ℝ) * r17 +
      (7 / 40 : ℝ) * r18 +
      (9 / 40 : ℝ) * r19 +
      (9 / 40 : ℝ) * r20 +
      (11 / 40 : ℝ) * r21 +
      (3 / 8 : ℝ) * r22 +
      (7 / 20 : ℝ) * r23 +
      (9 / 40 : ℝ) * r24 +
      (9 / 40 : ℝ) * r25 +
      (3 / 20 : ℝ) * r26 +
      (1 / 20 : ℝ) * r27 +
      (1 / 8 : ℝ) * r28 +
      (1 / 8 : ℝ) * r29
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])

private theorem unit_cell_7 (rows : O2UnitRows P a p w)
    (hlo : 53 / 500 ≤ a) (hhi : a ≤ 16 / 147) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.site (a + 2 * p) (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.site (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.site (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num)
  have r6 := rows.monotone (2 * a + 2 * p) (-a / 4 + p / 2 - w / 2 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.site (-a / 4 + p / 2 - w / 2 + 1 / 4) (-a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.monotone (-a / 4 + p / 2 - w / 2 + 1 / 4) (a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.monotone (3 * a) (3 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (4 * a) (4 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.site (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.monotone (-a / 12 + 37 / 84) (49 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.site (-a / 12 + 37 / 84) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.monotone (-a / 12 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.monotone (49 * a / 12) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.donor (a + 2 * p) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.donor (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.four (a + 5 / 42) (-2 * a + 37 / 84) (-2 * a + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r25
  have r26 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r26
  have r27 := rows.three (a / 2 + 47 / 168) (a / 2 + 47 / 168) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r27
  have r28 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a + 37 / 84) (3 * a) (2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (2 * p / 3 - 2 * w / 3 + 1 / 3) - a = (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) by ring] at r28
  have r29 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r29
  have r30 := rows.three (-2 * a + 37 / 84) (3 * a / 2 + 47 / 168) (3 * a / 2 + 47 / 168)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r30
  have r31 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r31
  have hbound : P (37 / 84) ≤ (41 * a / 120 + 13 * p / 75 + 91 * w / 150 + 1 / 15) := by
    linear_combination (3 / 50 : ℝ) * r0 +
      (1 / 25 : ℝ) * r1 +
      (9 / 25 : ℝ) * r2 +
      (1 / 10 : ℝ) * r3 +
      (1 / 10 : ℝ) * r4 +
      (1 / 10 : ℝ) * r5 +
      (1 / 10 : ℝ) * r6 +
      (2 / 25 : ℝ) * r7 +
      (9 / 50 : ℝ) * r8 +
      (1 / 10 : ℝ) * r9 +
      (1 / 10 : ℝ) * r10 +
      (1 / 10 : ℝ) * r11 +
      (1 / 10 : ℝ) * r12 +
      (1 / 10 : ℝ) * r13 +
      (1 / 10 : ℝ) * r14 +
      (1 / 5 : ℝ) * r15 +
      (1 / 5 : ℝ) * r16 +
      (1 / 5 : ℝ) * r17 +
      (9 / 50 : ℝ) * r18 +
      (13 / 50 : ℝ) * r19 +
      (2 / 25 : ℝ) * r20 +
      (9 / 50 : ℝ) * r21 +
      (3 / 50 : ℝ) * r22 +
      (2 / 5 : ℝ) * r23 +
      (27 / 50 : ℝ) * r24 +
      (1 / 5 : ℝ) * r25 +
      (4 / 25 : ℝ) * r26 +
      (1 / 25 : ℝ) * r27 +
      (1 / 10 : ℝ) * r28 +
      (9 / 50 : ℝ) * r29 +
      (1 / 25 : ℝ) * r30 +
      (9 / 50 : ℝ) * r31
  exact hbound.trans (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])

/-- The parameter-one certificate on the full range left by the block constraints. -/
theorem o2_unit_certificate (rows : O2UnitRows P a p w) (ha : a ≤ 16 / 147)
    (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p) (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p)
    (hW : w ≤ 37 / 84 - 4 * a) (h₉ : 9 * a + 7 * w + 2 * p ≤ 1)
    (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) : P (37 / 84) ≤ 3 / 28 := by
  have hlo : 197 / 2000 ≤ a := by linarith only [hf, h₉, h₁₀]
  rcases le_or_gt a (199 / 2000) with h | hlo
  · exact unit_cell_1 rows hlo h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (1 / 10) with h | hlo
  · exact unit_cell_2 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (201 / 2000) with h | hlo
  · exact unit_cell_3 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (51 / 500) with h | hlo
  · exact unit_cell_4 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (13 / 125) with h | hlo
  · exact unit_cell_5 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (53 / 500) with h | hlo
  · exact unit_cell_6 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  exact unit_cell_7 rows hlo.le ha hp hf hw₁ hw₂ hW h₉ h₁₀

end Erdos361.Row6
