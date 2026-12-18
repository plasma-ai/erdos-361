module

public import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Equality for the step-one donor of parameter one

The second cell keeps part of the slack of two pairs of rows. Each pair
charges the full length of its interval, independently of the profile there.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

theorem final_unit_cell_1 (rows : O2UnitRows P a p w)
    (hlo : 197 / 2000 ≤ a) (hhi : a ≤ 199 / 2000) (_hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi,
    hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r1 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r2 := rows.site (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-7 * a - 2 * p - 5 * w + 1) (by
    linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r3 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-7 * a - 2 * p - 5 * w + 1) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r4 := rows.empty 5 2 (-7 * a - 2 * p - 5 * w + 1) (-5 * a / 2 - p - w / 2 + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r5 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (41 * a / 12) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r6 := rows.empty 3 2 (41 * a / 12) (-a + 37 / 84) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r7 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by
    linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r8 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hf, hw₁,
    hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r9 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a
    / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith
      only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r9
  have r10 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2
    * p / 3 - w / 3 + 1 / 3) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith
      only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW,
      h₉, h₁₀])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r10
  have r11 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith
      only [hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hf, hw₁, hw₂, hW, h₉, h₁₀]

set_option maxHeartbeats 2000000 in
theorem final_unit_cell_2 (rows : O2UnitRows P a p w)
    (hlo : 199 / 2000 ≤ a) (hhi : a ≤ 1 / 10) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.empty 7 2 (-3 * a + 37 / 84) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r1 := rows.empty 4 4 (-7 * a / 2 + p - w + 1 / 2) (-a + p / 2 - w / 2 + 1 / 4) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r2 := rows.empty 8 1 (-a + p / 2 - w / 2 + 1 / 4) (3 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r3 := rows.empty 8 1 (3 * a / 2) (-2 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r4 := rows.empty 5 3 (-2 * a / 5 - 2 * p / 5 + 1 / 5) (-17 * a / 6 + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r5 := rows.empty 5 3 (-17 * a / 6 + 37 / 84) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r6 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 +
    1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r7 := rows.empty 8 1 (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (5 * a / 3) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r8 := rows.empty 8 1 (5 * a / 3) (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r9 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r10 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (11 * a / 6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r11 := rows.empty 6 2 (11 * a / 6) (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r12 := rows.empty 4 3 (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (-8 * a + 2 * p - 2 * w
    + 1) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r13 := rows.empty 4 3 (-8 * a + 2 * p - 2 * w + 1) (-3 * a + p - w + 1 / 2) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r14 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r15 := rows.empty 2 4 (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2
    + 1 / 4) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r16 := rows.site (-a / 2 + p / 2 - w / 2 + 1 / 4) (2 * p / 5 - 2 * w / 5 + 1 / 5) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r17 := rows.site (2 * p / 5 - 2 * w / 5 + 1 / 5) (a / 3 + p / 3 - w / 3 + 1 / 6) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r18 := rows.site (a / 3 + p / 3 - w / 3 + 1 / 6) (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 /
    7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r19 := rows.site (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (3 * a / 4 + p / 4 - w / 4 + 1
    / 8) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r20 := rows.site (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (2 * a) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r21 := rows.site (2 * a) (25 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉, h₁₀])
  have r22 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉,
      h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r23 := rows.site (25 * a / 12) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r24 := rows.monotone (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r25 := rows.site (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r26 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r27 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a / 2 + 47 / 168) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r28 := rows.empty 3 3 (-a / 2 + 47 / 168) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r29 := rows.empty 5 2 (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 /
    6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r30 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (7 * a / 3) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r31 := rows.empty 5 2 (7 * a / 3) (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r32 := rows.site (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-5 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r33 := rows.empty 5 2 (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-5 * a / 2 - p - w / 2 + 1 /
    2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r34 := rows.empty 5 2 (-5 * a / 2 - p - w / 2 + 1 / 2) (2 * a / 5 + 2 * p / 5 - 2 * w / 5 +
    1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r35 := rows.empty 5 2 (2 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (29 * a / 12) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r36 := rows.empty 5 2 (29 * a / 12) (-5 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r37 := rows.empty 7 1 (-5 * a / 2 + p - w + 1 / 2) (p / 2 - w / 2 + 1 / 4) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r38 := rows.empty 7 1 (p / 2 - w / 2 + 1 / 4) (5 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r39 := rows.empty 7 1 (5 * a / 2) (3 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r40 := rows.empty 7 1 (3 * a / 5 - 2 * p / 5 + 1 / 5) (31 * a / 12) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r41 := rows.empty 7 1 (31 * a / 12) (-2 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r42 := rows.empty 7 1 (-2 * a / 3 - 2 * p / 3 + 1 / 3) (-7 * a / 4 + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r43 := rows.empty 7 1 (-7 * a / 4 + 37 / 84) (a / 4 - p / 2 - w / 4 + 1 / 4) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r44 := rows.empty 7 1 (a / 4 - p / 2 - w / 4 + 1 / 4) (a / 4 + p / 2 - w / 2 + 1 / 4) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r45 := rows.empty 7 1 (a / 4 + p / 2 - w / 2 + 1 / 4) (11 * a / 4) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r46 := rows.empty 7 1 (11 * a / 4) (-2 * a - p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r47 := rows.empty 4 2 (-2 * a - p - w + 1 / 2) (-a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r48 := rows.empty 4 2 (-a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (-3 * a / 2 + 37 / 84) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r49 := rows.empty 4 2 (-3 * a / 2 + 37 / 84) (-2 * a + p - w + 1 / 2) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r50 := rows.site (-2 * a + p - w + 1 / 2) (-a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r51 := rows.site (-a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (a / 2 + p / 2 - w / 2 + 1 / 4)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r52 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (3 * a) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r53 := rows.site (3 * a) (-4 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉, h₁₀])
  have r54 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉,
      h₁₀]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r55 := rows.site (-4 * a / 3 + 37 / 84) (3 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉, h₁₀])
  have r56 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (41 * a / 12) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r57 := rows.monotone (-a + 37 / 84) (-3 * a / 2 + p - w + 1 / 2) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r58 := rows.empty 3 2 (41 * a / 12) (-3 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r59 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉, h₁₀])
  have r60 := rows.site (4 * a + w) (25 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂,
    hW, h₉, h₁₀])
  have r61 := rows.site (25 * a / 6) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉, h₁₀])
  have r62 := rows.site (3 * a + 5 / 42) (-a / 6 + 37 / 84) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉, h₁₀])
  have r63 := rows.site (-a / 6 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r64 := rows.site (3 * a / 2 + 47 / 168) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r65 := rows.site (-a / 12 + 37 / 84) (-a / 2 - p - w / 2 + 1 / 2) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r66 := rows.site (-a / 2 - p - w / 2 + 1 / 2) (37 / 84) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r67 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r68 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r69 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉,
    h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  have r70 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by
      linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r70
  have r71 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (4 * a
    - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by
      linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r71
  have r72 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a -
    2 * p + 2 * w) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by
      linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]) (by linarith only [hlo, hhi, hp,
      hf, hw₁, hw₂, hW, h₉, h₁₀])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (3 * a - 2 * p + 2 * w) - a = (2 * a - 2 * p + 2 * w) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r72
  have hbound : P (37 / 84) ≤ (-175 * a / 114 + 35 * p / 114 - 35 * w / 114 + 104 / 399)
      - ((5 * a / 7 - 2 * p / 7 + 1 / 7) - (2 * a + w)) / 152
      - ((-5 * a / 2 - p - w / 2 + 1 / 2) - (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5)) / 228 := by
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
      (34 / 152 : ℝ) * r24 +
      (2 / 152 : ℝ) * r25 +
      (7 / 19 : ℝ) * r26 +
      (15 / 19 : ℝ) * r27 +
      (15 / 19 : ℝ) * r28 +
      (15 / 19 : ℝ) * r29 +
      (15 / 19 : ℝ) * r30 +
      (15 / 19 : ℝ) * r31 +
      (84 / 228 : ℝ) * r32 +
      (96 / 228 : ℝ) * r33 +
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
  have hgap : 2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5 ≤ -5 * a / 2 - p - w / 2 + 1 / 2 := by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉, h₁₀]
  constructor
  · linarith only [hm, hbound, h₁₀, r24, r25, hgap]
  constructor
  · linarith only [hm, hbound, h₁₀, r24, r25, hgap]
  · linarith only [hm, hbound, h₁₀, r24, r25, hgap]


end Erdos361.Reciprocal
