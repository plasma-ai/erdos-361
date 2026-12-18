module

public import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict bounds for the unit donor from cell 3 onward -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

set_option maxHeartbeats 2000000 in
theorem final_unit_cell_3 (rows : O2UnitRows P a p w)
    (hlo : 1 / 10 < a) (hhi : a ≤ 201 / 2000) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.empty 7 2 (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (-3 * a / 5 + 2 * p / 5 - 2 * w /
    5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 7 2 (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (17 * a / 12) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.monotone (-a - p / 2 - w / 2 + 1 / 4) (-7 * a / 2 + p - w + 1 / 2) (by linarith
    only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.empty 8 1 (-a - p / 2 - w / 2 + 1 / 4) (-35 * a / 12 + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 7 2 (17 * a / 12) (-7 * a / 2 + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 8 1 (-35 * a / 12 + 37 / 84) (3 * a / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 8 1 (3 * a / 2) (-2 * a / 5 - 2 * p / 5 + 1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 5 3 (-2 * a / 5 - 2 * p / 5 + 1 / 5) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 8 1 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-11 * a / 4 + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 8 1 (-11 * a / 4 + 37 / 84) (5 * a / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.empty 8 1 (5 * a / 3) (-3 * a / 4 + p / 2 - w / 2 + 1 / 4) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.monotone (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-8 * a / 3 + 37 / 84) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (-3 * a - p - w + 1 / 2) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.monotone (-8 * a / 3 + 37 / 84) (7 * a / 4) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.empty 8 1 (-3 * a / 4 + p / 2 - w / 2 + 1 / 4) (7 * a / 4) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.empty 6 2 (-3 * a - p - w + 1 / 2) (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.empty 4 3 (-4 * a / 3 - 2 * p / 3 - 2 * w / 3 + 1 / 3) (23 * a / 12) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 4 3 (23 * a / 12) (-3 * a + p - w + 1 / 2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.site (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2 + 1 /
    4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (-a / 2 + p / 2 - w / 2 + 1 / 4) (2 * p / 5 - 2 * w / 5 + 1 / 5) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.site (2 * p / 5 - 2 * w / 5 + 1 / 5) (a / 3 + p / 3 - w / 3 + 1 / 6) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r23 := rows.site (a / 3 + p / 3 - w / 3 + 1 / 6) (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 /
    7) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r24 := rows.site (4 * a / 7 + 2 * p / 7 - 2 * w / 7 + 1 / 7) (3 * a / 4 + p / 4 - w / 4 + 1
    / 8) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r25 := rows.site (3 * a / 4 + p / 4 - w / 4 + 1 / 8) (2 * a) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.site (2 * a) (-7 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r27 := rows.full 2 (2 * a - 2 * p + 2 * w) (2 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.site (-7 * a / 3 + 37 / 84) (25 * a / 12) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r29 := rows.site (25 * a / 12) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉])
  have r30 := rows.full 2 (2 * a + w) (5 * a / 7 - 2 * p / 7 + 1 / 7) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r33 := rows.empty 3 3 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-a + 2 * p / 3 - 2 * w / 3 + 1
    / 3) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r34 := rows.empty 5 2 (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 /
    6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r35 := rows.site (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (2 * a / 5 - 2 * p / 5 - w / 5 + 1 /
    5) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r36 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (2 * a / 5 - 2 * p / 5 - w / 5 +
    1 / 5) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r37 := rows.empty 5 2 (2 * a / 5 - 2 * p / 5 - w / 5 + 1 / 5) (-2 * a + 37 / 84) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r38 := rows.monotone (-5 * a / 2 - p - w / 2 + 1 / 2) (-2 * a + 37 / 84) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r39 := rows.full 3 (3 * a - 2 * p + 2 * w) (3 * a + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r40 := rows.full 3 (3 * a + w) (-5 * a / 4 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r41 := rows.full 3 (-5 * a / 4 + 37 / 84) (19 * a / 6) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r42 := rows.full 3 (19 * a / 6) (2 * a + 5 / 42) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r43 := rows.full 3 (2 * a + 5 / 42) (3 * a + 2 * p + w) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
      norm_num; linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r44 := rows.monotone (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r45 := rows.site (3 * a + 2 * p + w) (2 * p / 3 - 2 * w / 3 + 1 / 3) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r46 := rows.monotone (2 * p / 3 - 2 * w / 3 + 1 / 3) (10 * a / 3) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r47 := rows.monotone (10 * a / 3) (-a + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r48 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (-a + 37 / 84) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r49 := rows.site (4 * a - 2 * p + 2 * w) (4 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r50 := rows.site (4 * a + w) (-a / 4 + 37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r51 := rows.site (-a / 4 + 37 / 84) (25 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r52 := rows.site (25 * a / 6) (3 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r53 := rows.site (3 * a + 5 / 42) (4 * a + 2 * p + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r54 := rows.site (4 * a + 2 * p + w) (13 * a / 3) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r55 := rows.site (13 * a / 3) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
    h₉])
  have r56 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r57 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r58 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r58
  have r59 := rows.three (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 - p - w / 2 + 1 / 2) (4 * a
    - 2 * p + 2 * w)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-3 * a / 2 - p - w / 2 + 1 / 2) - a = (-5 * a / 2 - p - w / 2 + 1 / 2) by ring,
    show (4 * a - 2 * p + 2 * w) - a = (3 * a - 2 * p + 2 * w) by ring] at r59
  have r60 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a - 2 * p / 3 - w / 3 + 1 / 3) (3 * a -
    2 * p + 2 * w) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]

set_option maxHeartbeats 2000000 in
theorem final_unit_cell_4 (rows : O2UnitRows P a p w)
    (hlo : 201 / 2000 ≤ a) (hhi : a ≤ 51 / 500) (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p)
    (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₉ : 9 * a + 7 * w + 2 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  intro hm
  have r0 := rows.empty 7 2 (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (4 * a / 3) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r1 := rows.empty 7 2 (4 * a / 3) (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r2 := rows.empty 7 2 (-3 * a / 5 + 2 * p / 5 - 2 * w / 5 + 1 / 5) (-7 * a / 2 + p - w + 1 /
    2) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r3 := rows.empty 8 1 (-7 * a / 2 + p - w + 1 / 2) (-a + p / 2 - w / 2 + 1 / 4) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r4 := rows.empty 8 1 (-a + p / 2 - w / 2 + 1 / 4) (-17 * a / 6 + 37 / 84) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r5 := rows.empty 8 1 (-17 * a / 6 + 37 / 84) (-5 * a / 3 - 2 * p / 3 + 1 / 3) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r6 := rows.empty 8 1 (-5 * a / 3 - 2 * p / 3 + 1 / 3) (-11 * a / 4 + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r7 := rows.empty 8 1 (-11 * a / 4 + 37 / 84) (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r8 := rows.empty 8 1 (-3 * a / 4 - p / 2 - w / 4 + 1 / 4) (-3 * a - p - 2 * w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r9 := rows.empty 6 2 (-3 * a - p - 2 * w + 1 / 2) (-3 * a - p - w + 1 / 2) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r10 := rows.empty 6 2 (-3 * a - p - w + 1 / 2) (-5 * a / 2 + 37 / 84) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r11 := rows.empty 6 2 (-5 * a / 2 + 37 / 84) (-3 * a + p - w + 1 / 2) (by norm_num) (by
    norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r12 := rows.empty 4 3 (-3 * a + p - w + 1 / 2) (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r13 := rows.site (-4 * a / 3 + 2 * p / 3 - 2 * w / 3 + 1 / 3) (-a / 2 + p / 2 - w / 2 + 1 /
    4) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r14 := rows.site (a + 5 / 42) (-a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi,
    hp, hf, hw₁, hw₂, hW, h₉])
  have r15 := rows.site (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r16 := rows.empty 3 3 (-a - 2 * p / 3 - w / 3 + 1 / 3) (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r17 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (2 * a / 3 + p / 3 - w / 3 + 1 /
    6) (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r18 := rows.empty 5 2 (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (-5 * a / 2 - p - w / 2 + 1 / 2)
    (by norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r19 := rows.site (-a + 2 * p / 3 - 2 * w / 3 + 1 / 3) (2 * a / 3 + p / 3 - w / 3 + 1 / 6)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r20 := rows.empty 5 2 (2 * a / 3 + p / 3 - w / 3 + 1 / 6) (-2 * a + 37 / 84) (by norm_num)
    (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r21 := rows.site (a / 2 + p / 2 - w / 2 + 1 / 4) (-4 * a / 3 + 37 / 84) (by linarith only
    [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r22 := rows.site (-4 * a / 3 + 37 / 84) (3 * a + w) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉])
  have r23 := rows.site (3 * a + w) (19 * a / 6) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂,
    hW, h₉])
  have r24 := rows.site (19 * a / 6) (2 * a + 5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r25 := rows.empty 3 2 (-3 * a / 2 - p - w / 2 + 1 / 2) (-3 * a / 2 + p - w + 1 / 2) (by
    norm_num) (by norm_num)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r26 := rows.monotone (-a + 37 / 84) (-3 * a / 2 + p - w + 1 / 2) (by linarith only [hlo,
    hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r27 := rows.site (3 * a + 5 / 42) (3 * a / 2 + 47 / 168) (by linarith only [hlo, hhi, hp,
    hf, hw₁, hw₂, hW, h₉])
  have r28 := rows.site (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hf, hw₁,
    hw₂, hW, h₉])
  have r29 := rows.donor (5 / 42) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by
    linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r30 := rows.donor (-2 * a - 2 * p / 3 - w / 3 + 1 / 3) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r31 := rows.donor (-7 * a / 2 - p - 3 * w / 2 + 1 / 2) (by linarith only [hlo, hhi, hp, hf,
    hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  have r32 := rows.three (a + 5 / 42) (37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (a + 5 / 42) - a = (5 / 42) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r32
  have r33 := rows.three (2 * a + 5 / 42) (-a + 37 / 84) (37 / 84)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (2 * a + 5 / 42) - a = (a + 5 / 42) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (37 / 84) - a = (-a + 37 / 84) by ring] at r33
  have r34 := rows.three (-a + 37 / 84) (-a + 37 / 84) (3 * a + 5 / 42)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a + 5 / 42) - a = (2 * a + 5 / 42) by ring] at r34
  have r35 := rows.four (-a - 2 * p / 3 - w / 3 + 1 / 3) (-5 * a / 2 - p - 3 * w / 2 + 1 / 2) (a /
    2 + p / 2 - w / 2 + 1 / 4) (-3 * a / 2 - p - w / 2 + 1 / 2)
    (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf,
      hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only
      [hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]) (by linarith only [hlo, hhi, hp, hf, hw₁, hw₂, hW,
      h₉])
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
  exfalso
  linarith only [hm, hbound, hlo, hhi, hp, hf, hw₁, hw₂, hW, h₉]


end Erdos361.Reciprocal
