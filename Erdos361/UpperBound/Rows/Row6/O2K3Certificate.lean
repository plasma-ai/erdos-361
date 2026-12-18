module

public import Erdos361.UpperBound.Rows.Row6.O2K3Rows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The remaining parameter-three scale cells

The secant of each positive part on its exact range supplies an affine upper bound.
-/

@[expose] public section

namespace Erdos361.Row6

variable {P : ℝ → ℝ} {a p w : ℝ}

private theorem k3_cell_1 (rows : O2K3Rows P a p w)
    (hlo : 3071 / 32000 ≤ a) (hhi : a ≤ 97 / 1000)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-35 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-6 * a - 6 * w + 1) (7 * a / 4) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-17 * a / 6 + 37 / 84) (11 * a / 6) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (11 * a / 6) (23 * a / 12) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-8 * a / 3 + 37 / 84) (-31 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.empty (-8 * a - w + 1) (a + 2 * w) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.lip (2 * a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.mono (35 * a / 12) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (-6 * a + 1) (3 * a + 3 * w) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-6 * a + 1) (-a / 6 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (3 * a / 2 + 47 / 168) (-5 * a - 2 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.lip (-5 * a - 2 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12 := rows.empty (-17 * a / 6 + 37 / 84) (7 * a / 4) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r13 := rows.empty (-8 * a / 3 + 37 / 84) (-8 * a - w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r14raw := rows.clipped (3 * a) (-19 * a / 12 + 37 / 84)
  rw [show (-19 * a / 12 + 37 / 84) - (3 * a) = (-55 * a / 12 + 37 / 84) by ring] at r14raw
  have r14 : P (-19 * a / 12 + 37 / 84) - P (3 * a) ≤ (-185 * a / 308 + 3589 / 61600) :=
    r14raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15 := rows.empty (a + 2 * w) (-7 * a + 12 * p - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r16raw := rows.clipped (2 * a) (-31 * a / 12 + 37 / 84)
  rw [show (-31 * a / 12 + 37 / 84) - (2 * a) = (-55 * a / 12 + 37 / 84) by ring] at r16raw
  have r16 : P (-31 * a / 12 + 37 / 84) - P (2 * a) ≤ (-185 * a / 308 + 3589 / 61600) :=
    r16raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17raw := rows.clipped (13 * a / 3) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (13 * a / 3) = (-4 * a / 3 + 3 * w) by ring] at r17raw
  have r17 : P (3 * a + 3 * w) - P (13 * a / 3) ≤ (-5468 * a / 4941 + 1367 * w / 549 + 9569 / 4941000) :=
    r17raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r18raw := rows.clipped (-a / 6 + 37 / 84) (3 * a / 2 + 47 / 168)
  rw [show (3 * a / 2 + 47 / 168) - (-a / 6 + 37 / 84) = (5 * a / 3 - 9 / 56) by ring] at r18raw
  have r18 : P (3 * a / 2 + 47 / 168) - P (-a / 6 + 37 / 84) ≤ (640 * a / 693 - 3071 / 34650) :=
    r18raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r19raw := rows.clipped (-7 * a + 12 * p - 6 * w + 1) (23 * a / 12)
  rw [show (23 * a / 12) - (-7 * a + 12 * p - 6 * w + 1) = (107 * a / 12 - 12 * p + 6 * w - 1) by ring] at r19raw
  have r19 : P (23 * a / 12) - P (-7 * a + 12 * p - 6 * w + 1) ≤ (0) :=
    r19raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r20raw := rows.clipped (-6 * a + 1) (13 * a / 3)
  rw [show (13 * a / 3) - (-6 * a + 1) = (31 * a / 3 - 1) by ring] at r20raw
  have r20 : P (13 * a / 3) - P (-6 * a + 1) ≤ (224 * a / 99 - 21497 / 99000) :=
    r20raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r21 := rows.empty (-35 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r22raw := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r22raw
  have r22 : P (2 * a + 2 * w) - P (35 * a / 12) ≤ (-104093 * a / 211476 + 18926 * w / 17623 + 160871 / 70492000) :=
    r22raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r23 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r24 := rows.reflect 6 (-6 * a - 6 * w + 1) (-6 * a + 1) (Or.inr rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r25 := rows.growthTwo
  have r26 := rows.growthThree
  have r27 := rows.reflect 5 (-6 * a - 5 * w + 1) (-6 * a + 1) (Or.inl rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have hbound : P (37 / 84) ≤ (2057478709562245684 * a / 15986398731606261 - 909290 * p / 1531 + 321007491926609960 * w / 1776266525734029 - 471336134092246763261 / 31972797463212522000) := by
    linear_combination r0 +
      (3576748382 / 183592927 : ℝ) * r1 +
      (3576748382 / 183592927 : ℝ) * r2 +
      (3576748382 / 183592927 : ℝ) * r3 +
      (3576748382 / 183592927 : ℝ) * r4 +
      (3576748382 / 183592927 : ℝ) * r5 +
      (3631342571 / 183592927 : ℝ) * r6 +
      (60109 / 1531 : ℝ) * r7 +
      (5151079197 / 138935188 : ℝ) * r8 +
      r9 +
      r10 +
      r11 +
      (3576748382 / 183592927 : ℝ) * r12 +
      (3576748382 / 183592927 : ℝ) * r13 +
      (60109 / 1531 : ℝ) * r14 +
      (3576748382 / 183592927 : ℝ) * r15 +
      (3576748382 / 183592927 : ℝ) * r16 +
      (303692335 / 138935188 : ℝ) * r17 +
      r18 +
      (3576748382 / 183592927 : ℝ) * r19 +
      (303692335 / 138935188 : ℝ) * r20 +
      r21 +
      (60109 / 1531 : ℝ) * r22 +
      r23 +
      (3760341309 / 183592927 : ℝ) * r24 +
      (60109 / 1531 : ℝ) * r25 +
      (60109 / 1531 : ℝ) * r26 +
      (3631342571 / 183592927 : ℝ) * r27
  exact hbound.trans (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_2 (rows : O2K3Rows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 49 / 500)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-35 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.empty (-17 * a / 6 + 37 / 84) (7 * a / 4) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-17 * a / 6 + 37 / 84) (-11 * a / 4 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-11 * a / 4 + 37 / 84) (-8 * a - w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-8 * a - w + 1) (-8 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.mono (a + 2 * w) (-7 * a - 12 * p + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.lip (2 * a) (-6 * a - 5 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.mono (35 * a / 12) (3 * a) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (17 * a / 4) (-5 * a - 2 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-6 * a + 1) (3 * a + 3 * w) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (3 * a / 2 + 47 / 168) (37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.empty (a + 2 * w) (-8 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12raw := rows.clipped (2 * a) (-5 * a / 2 + 37 / 84)
  rw [show (-5 * a / 2 + 37 / 84) - (2 * a) = (-9 * a / 2 + 37 / 84) by ring] at r12raw
  have r12 : P (-5 * a / 2 + 37 / 84) - P (2 * a) ≤ (-167 * a / 42 + 1169 / 3000) :=
    r12raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r13raw := rows.clipped (-a / 4 + 37 / 84) (17 * a / 4)
  rw [show (17 * a / 4) - (-a / 4 + 37 / 84) = (9 * a / 2 - 37 / 84) by ring] at r13raw
  have r13 : P (17 * a / 4) - P (-a / 4 + 37 / 84) ≤ (11 * a / 21 - 1067 / 21000) :=
    r13raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14raw := rows.clipped (-6 * a + 1) (-a / 4 + 37 / 84)
  rw [show (-a / 4 + 37 / 84) - (-6 * a + 1) = (23 * a / 4 - 47 / 84) by ring] at r14raw
  have r14 : P (-a / 4 + 37 / 84) - P (-6 * a + 1) ≤ (167 * a / 42 - 16199 / 42000) :=
    r14raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15raw := rows.clipped (-5 * a - 2 * w + 1) (3 * a / 2 + 47 / 168)
  rw [show (3 * a / 2 + 47 / 168) - (-5 * a - 2 * w + 1) = (13 * a / 2 + 2 * w - 121 / 168) by ring] at r15raw
  have r15 : P (3 * a / 2 + 47 / 168) - P (-5 * a - 2 * w + 1) ≤ (332 * a / 133 + 1328 * w / 1729 - 50879 / 185250) :=
    r15raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r16raw := rows.clipped (-35 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-35 * a / 12 + 37 / 84) = (-37 * a / 12 - 6 * w + 47 / 84) by ring] at r16raw
  have r16 : P (-6 * a - 6 * w + 1) - P (-35 * a / 12 + 37 / 84) ≤ (-55315 * a / 24962 - 53820 * w / 12481 + 10187827 / 24962000) :=
    r16raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17raw := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r17raw
  have r17 : P (2 * a + 2 * w) - P (35 * a / 12) ≤ (-451 * a / 8532 + 82 * w / 711 + 2747 / 4266000) :=
    r17raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r18 := rows.empty (7 * a / 4) (-6 * a - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r19raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a - 12 * p + 1)
  rw [show (-7 * a - 12 * p + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 - 12 * p + 47 / 84) by ring] at r19raw
  have r19 : P (-7 * a - 12 * p + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-33 * a / 203 - 88 * p / 203 + 12617 / 609000) :=
    r19raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r20raw := rows.clipped (3 * a + 5 / 42) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a + 5 / 42) = (3 * w - 5 / 42) by ring] at r20raw
  have r20 : P (3 * a + 3 * w) - P (3 * a + 5 / 42) ≤ (806 * w / 287 - 23777 / 215250) :=
    r20raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r21raw := rows.clipped (-6 * a + 1) (3 * a + 5 / 42)
  rw [show (3 * a + 5 / 42) - (-6 * a + 1) = (9 * a - 37 / 42) by ring] at r21raw
  have r21 : P (3 * a + 5 / 42) - P (-6 * a + 1) ≤ (22 * a / 21 - 1067 / 10500) :=
    r21raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r22 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r23 := rows.reflect 6 (-6 * a - 6 * w + 1) (-6 * a + 1) (Or.inr rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r24 := rows.growthTwo
  have r25 := rows.growthThree
  have r26 := rows.reflect 5 (-6 * a - 5 * w + 1) (-6 * a + 1) (Or.inl rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have hbound : P (37 / 84) ≤ (900610845192741799 * a / 21109191583016160 - 759119108749 * p / 1022454160 + 2705054310496333417 * w / 13927213757070432 - 32791780891319368598627 / 6058337984325637920000) := by
    linear_combination r0 +
      (293173171 / 10073440 : ℝ) * r1 +
      (293173171 / 10073440 : ℝ) * r2 +
      (293173171 / 10073440 : ℝ) * r3 +
      (293173171 / 10073440 : ℝ) * r4 +
      (293173171 / 10073440 : ℝ) * r5 +
      (193596759 / 10073440 : ℝ) * r6 +
      (10051 / 208 : ℝ) * r7 +
      r8 +
      (34794607 / 1007344 : ℝ) * r9 +
      r10 +
      (293173171 / 10073440 : ℝ) * r11 +
      (293173171 / 10073440 : ℝ) * r12 +
      r13 +
      r14 +
      r15 +
      r16 +
      (10051 / 208 : ℝ) * r17 +
      (293173171 / 10073440 : ℝ) * r18 +
      (293173171 / 10073440 : ℝ) * r19 +
      (6941193 / 503672 : ℝ) * r20 +
      (6941193 / 503672 : ℝ) * r21 +
      r22 +
      (303246611 / 10073440 : ℝ) * r23 +
      (10051 / 208 : ℝ) * r24 +
      (10051 / 208 : ℝ) * r25 +
      (193596759 / 10073440 : ℝ) * r26
  exact hbound.trans (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_3 (rows : O2K3Rows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 99 / 1000)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-6 * a - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-11 * a / 4 + 37 / 84) (a + 2 * w) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-7 * a - 3 * w + 1) (-7 * a + 12 * p - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-5 * a / 2 + 37 / 84) (2 * a) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-6 * a - 3 * w + 1) (-6 * a + 12 * p - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.lip (-6 * a - 3 * w + 1) (-6 * a + 12 * p - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.mono (-6 * a + 12 * p - 6 * w + 1) (3 * a) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.lip (-a / 3 + 37 / 84) (25 * a / 6) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (25 * a / 6) (-a / 4 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-a / 4 + 37 / 84) (17 * a / 4) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (17 * a / 4) (-5 * a - 2 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.lip (-5 * a - 2 * w + 1) (37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12raw := rows.clipped (-7 * a - 3 * w + 1) (a + 2 * w)
  rw [show (a + 2 * w) - (-7 * a - 3 * w + 1) = (8 * a + 5 * w - 1) by ring] at r12raw
  have r12 : P (a + 2 * w) - P (-7 * a - 3 * w + 1) ≤ (0) :=
    r12raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r13raw := rows.clipped (-6 * a - 3 * w + 1) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-6 * a - 3 * w + 1) = (8 * a + 5 * w - 1) by ring] at r13raw
  have r13 : P (2 * a + 2 * w) - P (-6 * a - 3 * w + 1) ≤ (0) :=
    r13raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a + 12 * p - 6 * w + 1)
  rw [show (-7 * a + 12 * p - 6 * w + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 + 12 * p - 6 * w + 47 / 84) by ring] at r14raw
  have r14 : P (-7 * a + 12 * p - 6 * w + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-3165 * a / 2254 + 4220 * p / 1127 - 2110 * w / 1127 + 200661 / 1127000) :=
    r14raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15raw := rows.clipped (-a / 3 + 37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (-a / 3 + 37 / 84) = (10 * a / 3 + 3 * w - 37 / 84) by ring] at r15raw
  have r15 : P (3 * a + 3 * w) - P (-a / 3 + 37 / 84) ≤ (16580 * a / 5439 + 4974 * w / 1813 - 363931 / 906500) :=
    r15raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r16raw := rows.clipped (-6 * a + 1) (-a / 3 + 37 / 84)
  rw [show (-a / 3 + 37 / 84) - (-6 * a + 1) = (17 * a / 3 - 47 / 84) by ring] at r16raw
  have r16 : P (-a / 3 + 37 / 84) - P (-6 * a + 1) ≤ (31 * a / 21 - 217 / 1500) :=
    r16raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17 := rows.empty (-11 * a / 4 + 37 / 84) (-6 * a - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r18raw := rows.clipped (-a / 4 + 37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (-a / 4 + 37 / 84) = (13 * a / 4 + 3 * w - 37 / 84) by ring] at r18raw
  have r18 : P (3 * a + 3 * w) - P (-a / 4 + 37 / 84) ≤ (20813 * a / 14574 + 3202 * w / 2429 - 2758523 / 14574000) :=
    r18raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r19 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r20 := rows.reflect 6 (-6 * a - 6 * w + 1) (-6 * a + 1) (Or.inr rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r21 := rows.growthTwo
  have r22 := rows.growthThree
  have hbound : P (37 / 84) ≤ (660999568828559 * a / 4632658905798 + 9105965718 * p / 47988787 - 2382724152050512 * w / 60996675593007 - 35492453371580483 / 2316329452899000) := by
    linear_combination r0 +
      (35457 / 539 : ℝ) * r1 +
      (35457 / 539 : ℝ) * r2 +
      (35457 / 539 : ℝ) * r3 +
      (128509345 / 894201 : ℝ) * r4 +
      (69686182 / 894201 : ℝ) * r5 +
      (35457 / 539 : ℝ) * r6 +
      (2184925 / 53361 : ℝ) * r7 +
      (2184925 / 53361 : ℝ) * r8 +
      r9 +
      r10 +
      r11 +
      (35457 / 539 : ℝ) * r12 +
      (35457 / 539 : ℝ) * r13 +
      (35457 / 539 : ℝ) * r14 +
      (1378679 / 53361 : ℝ) * r15 +
      (35996 / 539 : ℝ) * r16 +
      (35457 / 539 : ℝ) * r17 +
      (2131564 / 53361 : ℝ) * r18 +
      r19 +
      (35996 / 539 : ℝ) * r20 +
      (35457 / 539 : ℝ) * r21 +
      (35457 / 539 : ℝ) * r22
  exact hbound.trans (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_4 (rows : O2K3Rows P a p w)
    (hlo : 99 / 1000 ≤ a) (hhi : a ≤ 25 / 252)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.mono (7 * a / 4) (-7 * a - 12 * p + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-5 * a / 2 + 37 / 84) (2 * a) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (2 * a + 2 * w) (-19 * a / 12 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-19 * a / 12 + 37 / 84) (-3 * a / 2 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-3 * a / 2 + 37 / 84) (3 * a) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.lip (-6 * a + 1) (-a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.empty (7 * a / 4) (-8 * a / 3 + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a - 12 * p + 1)
  rw [show (-7 * a - 12 * p + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 - 12 * p + 47 / 84) by ring] at r7raw
  have r7 : P (-7 * a - 12 * p + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-9 * a / 7 - 24 * p / 7 + 193 / 1176) :=
    r7raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r8raw := rows.clipped (2 * a) (-29 * a / 12 + 37 / 84)
  rw [show (-29 * a / 12 + 37 / 84) - (2 * a) = (-53 * a / 12 + 37 / 84) by ring] at r8raw
  have r8 : P (-29 * a / 12 + 37 / 84) - P (2 * a) ≤ (-53 * a / 12 + 37 / 84) :=
    r8raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r9raw := rows.clipped (-29 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-29 * a / 12 + 37 / 84) = (-43 * a / 12 - 6 * w + 47 / 84) by ring] at r9raw
  have r9 : P (-6 * a - 6 * w + 1) - P (-29 * a / 12 + 37 / 84) ≤ (0) :=
    r9raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r10raw := rows.clipped (-a / 3 + 37 / 84) (49 * a / 12)
  rw [show (49 * a / 12) - (-a / 3 + 37 / 84) = (53 * a / 12 - 37 / 84) by ring] at r10raw
  have r10 : P (49 * a / 12) - P (-a / 3 + 37 / 84) ≤ (0) :=
    r10raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r11raw := rows.clipped (-8 * a / 3 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-8 * a / 3 + 37 / 84) = (-10 * a / 3 - 6 * w + 47 / 84) by ring] at r11raw
  have r11 : P (-6 * a - 6 * w + 1) - P (-8 * a / 3 + 37 / 84) ≤ (-68750 * a / 49083 - 41250 * w / 16361 + 15939 / 65444) :=
    r11raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r12 := rows.empty (-8 * a / 3 + 37 / 84) (-6 * a - 6 * w + 1) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r13raw := rows.clipped (49 * a / 12) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (49 * a / 12) = (-13 * a / 12 + 3 * w) by ring] at r13raw
  have r13 : P (3 * a + 3 * w) - P (49 * a / 12) ≤ (-287469 * a / 270356 + 199017 * w / 67589 + 351 / 1081424) :=
    r13raw.trans (max_le (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]) (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r15 := rows.reflect 6 (-6 * a - 6 * w + 1) (-6 * a + 1) (Or.inr rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r16 := rows.growthTwo
  have r17 := rows.growthThree
  have r18 := rows.triple
  rw [show (37 / 84 : ℝ) - 3 * a = -3 * a + 37 / 84 by ring] at r18
  have hbound : P (37 / 84) ≤ (4696063550180638 * a / 44052695908473 - 21443027 * p / 13279 + 1194071381582433 * w / 2097747424213 - 3760784952941343 / 205579247572874) := by
    linear_combination (61704 / 1897 : ℝ) * r0 +
      (61704 / 1897 : ℝ) * r1 +
      (702 / 7 : ℝ) * r2 +
      (702 / 7 : ℝ) * r3 +
      (702 / 7 : ℝ) * r4 +
      (702 / 7 : ℝ) * r5 +
      (61704 / 1897 : ℝ) * r6 +
      (61704 / 1897 : ℝ) * r7 +
      (128538 / 1897 : ℝ) * r8 +
      (128538 / 1897 : ℝ) * r9 +
      (702 / 7 : ℝ) * r10 +
      (40531 / 3794 : ℝ) * r11 +
      (82877 / 3794 : ℝ) * r12 +
      (702 / 7 : ℝ) * r13 +
      r14 +
      (702 / 7 : ℝ) * r15 +
      (702 / 7 : ℝ) * r16 +
      (702 / 7 : ℝ) * r17 +
      r18
  exact hbound.trans (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

/-- The four exact duals from the lower proof through the upper Lev bound. -/
theorem o2_k3_certificate (rows : O2K3Rows P a p w)
    (hlo : 3071 / 32000 ≤ a) (hhi : a ≤ 25 / 252)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt a (97 / 1000) with h | hlo
  · exact k3_cell_1 rows hlo h hp hw₁ hw₂ hw₃ h₈ h₉
  rcases le_or_gt a (49 / 500) with h | hlo
  · exact k3_cell_2 rows hlo.le h hp hw₁ hw₂ hw₃ h₈ h₉
  rcases le_or_gt a (99 / 1000) with h | hlo
  · exact k3_cell_3 rows hlo.le h hp hw₁ hw₂ hw₃ h₈ h₉
  exact k3_cell_4 rows hlo.le hhi hp hw₁ hw₂ hw₃ h₈ h₉

end Erdos361.Row6
