module

public import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict bounds for the unit donor from cell 5 onward -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

set_option maxHeartbeats 2000000 in
theorem final_unit_cell_5 (rows : O2UnitRows P a p w)
    (hlo : 51 / 500 ≤ a) (hhi : a ≤ 13 / 125) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.empty 7 2 (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (-a / 3 - p / 3 + 1 / 6) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 2 6 (-a / 3 - p / 3 + 1 / 6) (-a / 3 + p / 3 - w / 3 + 1 / 6) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.empty 7 2 (-a / 3 + p / 3 - w / 3 + 1 / 6) (-7 * a / 2 + p - w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.site (-7 * a / 2 + p - w + 1 / 2) (17 * a / 12) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 8 1 (17 * a / 12) (-5 * a / 3 - 2 * p / 3 - w + 1 / 3) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 - w + 1 / 3) (-5 * a / 3 - 2 * p / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 5 3 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 +
    1 / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 8 1 (-5 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-8 * a + 2 * p - 2 * w +
    1) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.site (-8 * a + 2 * p - 2 * w + 1) (-5 * a / 2 + 37 / 84) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 6 2 (-5 * a / 2 + 37 / 84) (-3 * a + p - w + 1 / 2) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.site (-3 * a + p - w + 1 / 2) (-a / 2 - p / 2 + 1 / 4) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 2 4 (-a / 2 - p / 2 + 1 / 4) (-a / 2 + p / 2 - w / 2 + 1 / 4) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r13 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num)
  have r15 := rows.monotone (2 * a + 2 * p) (2 * a + 2 * p + w) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.monotone (2 * a + 2 * p + w) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith
    only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.monotone (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (2 * a / 3 - p / 3 + 1 / 6) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-2 * a + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 - p / 3 + 1 / 6) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.monotone (-5 * a / 2 - p - w / 2 + 1 / 2) (-5 * a / 2 + p - w + 1 / 2) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.empty 5 2 (2 * a / 3 - p / 3 + 1 / 6) (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (-5 * a / 2 + p - w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (3 * a) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.site (3 * a) (37 * a / 12) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉])
  have r27 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r29 := rows.site (37 * a / 12) (3 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r30 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.monotone (2 * p / 3 - 2 * w / 3 + 1 / 3) (-3 * a / 2 - p - w / 2 + 1 / 2) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r33 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r34 := rows.site (4 * a + w) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r35 := rows.site (3 * a + 5 / 42) (-a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r36 := rows.site (4 * a + 2 * p + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r37 := rows.site (-a / 12 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉])
  have r38 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r39 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r40 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r41 := rows.donor (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r42 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r42
  have r43 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2
    * p / 3 - w / 3 + 1 / 3) (4 * a - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r43
  have r44 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r44
  have r45 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r45
  have r46 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (a /
    2 + p / 2 - w / 2 + 1 / 4) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) - a = (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) by ring,
    show (a / 2 + p / 2 - w / 2 + 1 / 4) - a = (-a / 2 + p / 2 - w / 2 + 1 / 4) by ring,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring] at r46
  have r47 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a)
    (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]

theorem final_unit_cell_6 (rows : O2UnitRows P a p w)
    (hlo : 13 / 125 ≤ a) (hhi : a ≤ 53 / 500) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r1 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num)
  have r3 := rows.monotone (2 * a + 2 * p) (a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r4 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-5 * a / 2 - p - w / 2 + 1 / 2)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.monotone (-2 * a + 37 / 84) (-5 * a / 2 + p - w + 1 / 2) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 5 2 (-5 * a / 2 - p - w / 2 + 1 / 2) (-5 * a / 2 + p - w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.monotone (3 * a) (3 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r10 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.site (3 * a + 2 * p) (2 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r14 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (4 * a) (4 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r16 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r17 := rows.site (4 * a + w) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r18 := rows.site (4 * a + 2 * p + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r19 := rows.site (3 * a + 5 / 42) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r21 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r24
  have r25 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r25
  have r26 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r26
  have r27 := rows.four (a + 5 / 42) (-2 * a + 37 / 84) (-2 * a + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r27
  have r28 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a
    + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r28
  have r29 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a + 37 / 84) (3 * a) (2 * p / 3 - 2
    * w / 3 + 1 / 3)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]

theorem final_unit_cell_7 (rows : O2UnitRows P a p w)
    (hlo : 53 / 500 ≤ a) (hhi : a ≤ 16 / 147) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.site (a + 2 * p) (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.site (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (-2 * a - 2 * p / 3 - w / 3 + 1 /
    3) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.site (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (5 / 42) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.monotone (2 * a) (2 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r4 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.full 2 (2 * a + w) (2 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num)
  have r6 := rows.monotone (2 * a + 2 * p) (-a / 4 + p / 2 - w / 2 + 1 / 4) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.site (-a / 4 + p / 2 - w / 2 + 1 / 4) (-a / 2 + 47 / 168) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.monotone (-a / 4 + p / 2 - w / 2 + 1 / 4) (a + 5 / 42) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.monotone (3 * a) (3 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r11 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.full 3 (3 * a + w) (3 * a + 2 * p) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.full 3 (3 * a + 2 * p) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (4 * a) (4 * a - 2 * p + 2 * w) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r16 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r17 := rows.site (4 * a + w) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉])
  have r18 := rows.monotone (-a / 12 + 37 / 84) (49 * a / 12) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r19 := rows.site (-a / 12 + 37 / 84) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r20 := rows.monotone (-a / 12 + 37 / 84) (3 * a / 2 + 47 / 168) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.monotone (49 * a / 12) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r22 := rows.donor (a + 2 * p) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.donor (-5 * a / 4 - p / 2 - 3 * w / 4 + 1 / 4) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.four (a + 5 / 42) (-2 * a + 37 / 84) (-2 * a + 37 / 84) (4 * a)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (4 * a) - a = (3 * a) by ring] at r25
  have r26 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r26
  have r27 := rows.three (a / 2 + 47 / 168) (a / 2 + 47 / 168) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a / 2 + 47 / 168) - a = (-a / 2 + 47 / 168) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r27
  have r28 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-2 * a + 37 / 84) (3 * a) (2 * p / 3 - 2
    * w / 3 + 1 / 3)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
  simp only [windowMass,
    show (-a - 2 * p / 3 - w / 3 + 1 / 3) - a = (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (2 * p / 3 - 2 * w / 3 + 1 / 3) - a = (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) by ring] at r28
  have r29 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r29
  have r30 := rows.three (-2 * a + 37 / 84) (3 * a / 2 + 47 / 168) (3 * a / 2 + 47 / 168)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (3 * a / 2 + 47 / 168) - a = (a / 2 + 47 / 168) by ring] at r30
  have r31 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]


end Erdos361.Reciprocal
