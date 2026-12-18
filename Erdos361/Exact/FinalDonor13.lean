module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.O2K3Rows
import Erdos361.UpperBound.Rows.Row6.O2K3Words
import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Excluding a step-one donor of parameter three at equality

The eighth and ninth blocks restrict the scale. The four interval
certificates give strict upper bounds even on their closed cells.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

private theorem k3_cell_1 (rows : O2K3Rows P a p w)
    (hlo : 3071 / 32000 ≤ a) (hhi : a ≤ 97 / 1000)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-35 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-6 * a - 6 * w + 1) (7 * a / 4)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-17 * a / 6 + 37 / 84) (11 * a / 6)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (11 * a / 6) (23 * a / 12)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-8 * a / 3 + 37 / 84) (-31 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.empty (-8 * a - w + 1) (a + 2 * w)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.lip (2 * a) (-6 * a - 5 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.mono (35 * a / 12) (-19 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (-6 * a + 1) (3 * a + 3 * w)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-6 * a + 1) (-a / 6 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (3 * a / 2 + 47 / 168) (-5 * a - 2 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.lip (-5 * a - 2 * w + 1) (37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12 := rows.empty (-17 * a / 6 + 37 / 84) (7 * a / 4)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r13 := rows.empty (-8 * a / 3 + 37 / 84) (-8 * a - w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r14raw := rows.clipped (3 * a) (-19 * a / 12 + 37 / 84)
  rw [show (-19 * a / 12 + 37 / 84) - (3 * a) = (-55 * a / 12 + 37 / 84) by ring] at r14raw
  have r14 : P (-19 * a / 12 + 37 / 84) - P (3 * a) ≤ (-185 * a / 308 + 3589 / 61600) :=
    r14raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15 := rows.empty (a + 2 * w) (-7 * a + 12 * p - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r16raw := rows.clipped (2 * a) (-31 * a / 12 + 37 / 84)
  rw [show (-31 * a / 12 + 37 / 84) - (2 * a) = (-55 * a / 12 + 37 / 84) by ring] at r16raw
  have r16 : P (-31 * a / 12 + 37 / 84) - P (2 * a) ≤ (-185 * a / 308 + 3589 / 61600) :=
    r16raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17raw := rows.clipped (13 * a / 3) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (13 * a / 3) = (-4 * a / 3 + 3 * w) by ring] at r17raw
  have r17 : P (3 * a + 3 * w) - P (13 * a / 3) ≤ (-5468 * a / 4941 + 1367 * w / 549 + 9569 /
    4941000) :=
    r17raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r18raw := rows.clipped (-a / 6 + 37 / 84) (3 * a / 2 + 47 / 168)
  rw [show (3 * a / 2 + 47 / 168) - (-a / 6 + 37 / 84) = (5 * a / 3 - 9 / 56) by ring] at r18raw
  have r18 : P (3 * a / 2 + 47 / 168) - P (-a / 6 + 37 / 84) ≤ (640 * a / 693 - 3071 / 34650) :=
    r18raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r19raw := rows.clipped (-7 * a + 12 * p - 6 * w + 1) (23 * a / 12)
  rw [show (23 * a / 12) - (-7 * a + 12 * p - 6 * w + 1) = (107 * a / 12 - 12 * p + 6 * w - 1) by
    ring] at r19raw
  have r19 : P (23 * a / 12) - P (-7 * a + 12 * p - 6 * w + 1) ≤ (0) :=
    r19raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r20raw := rows.clipped (-6 * a + 1) (13 * a / 3)
  rw [show (13 * a / 3) - (-6 * a + 1) = (31 * a / 3 - 1) by ring] at r20raw
  have r20 : P (13 * a / 3) - P (-6 * a + 1) ≤ (224 * a / 99 - 21497 / 99000) :=
    r20raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r21 := rows.empty (-35 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r22raw := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r22raw
  have r22 : P (2 * a + 2 * w) - P (35 * a / 12) ≤ (-104093 * a / 211476 + 18926 * w / 17623 +
    160871 / 70492000) :=
    r22raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r23 := rows.donor (-3 * a + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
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
  have hbound : P (37 / 84) ≤ (2057478709562245684 * a / 15986398731606261 - 909290 * p / 1531 +
    321007491926609960 * w / 1776266525734029 - 471336134092246763261 / 31972797463212522000) := by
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
  exact hbound.trans_lt
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_2 (rows : O2K3Rows P a p w)
    (hlo : 97 / 1000 ≤ a) (hhi : a ≤ 49 / 500)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-35 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.empty (-17 * a / 6 + 37 / 84) (7 * a / 4)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-17 * a / 6 + 37 / 84) (-11 * a / 4 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-11 * a / 4 + 37 / 84) (-8 * a - w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-8 * a - w + 1) (-8 * a / 3 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.mono (a + 2 * w) (-7 * a - 12 * p + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.lip (2 * a) (-6 * a - 5 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.mono (35 * a / 12) (3 * a)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (17 * a / 4) (-5 * a - 2 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-6 * a + 1) (3 * a + 3 * w)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (3 * a / 2 + 47 / 168) (37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.empty (a + 2 * w) (-8 * a / 3 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12raw := rows.clipped (2 * a) (-5 * a / 2 + 37 / 84)
  rw [show (-5 * a / 2 + 37 / 84) - (2 * a) = (-9 * a / 2 + 37 / 84) by ring] at r12raw
  have r12 : P (-5 * a / 2 + 37 / 84) - P (2 * a) ≤ (-167 * a / 42 + 1169 / 3000) :=
    r12raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r13raw := rows.clipped (-a / 4 + 37 / 84) (17 * a / 4)
  rw [show (17 * a / 4) - (-a / 4 + 37 / 84) = (9 * a / 2 - 37 / 84) by ring] at r13raw
  have r13 : P (17 * a / 4) - P (-a / 4 + 37 / 84) ≤ (11 * a / 21 - 1067 / 21000) :=
    r13raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14raw := rows.clipped (-6 * a + 1) (-a / 4 + 37 / 84)
  rw [show (-a / 4 + 37 / 84) - (-6 * a + 1) = (23 * a / 4 - 47 / 84) by ring] at r14raw
  have r14 : P (-a / 4 + 37 / 84) - P (-6 * a + 1) ≤ (167 * a / 42 - 16199 / 42000) :=
    r14raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15raw := rows.clipped (-5 * a - 2 * w + 1) (3 * a / 2 + 47 / 168)
  rw [show (3 * a / 2 + 47 / 168) - (-5 * a - 2 * w + 1) = (13 * a / 2 + 2 * w - 121 / 168) by ring]
    at r15raw
  have r15 : P (3 * a / 2 + 47 / 168) - P (-5 * a - 2 * w + 1) ≤ (332 * a / 133 + 1328 * w / 1729 -
    50879 / 185250) :=
    r15raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r16raw := rows.clipped (-35 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-35 * a / 12 + 37 / 84) = (-37 * a / 12 - 6 * w + 47 / 84) by
    ring] at r16raw
  have r16 : P (-6 * a - 6 * w + 1) - P (-35 * a / 12 + 37 / 84) ≤ (-55315 * a / 24962 - 53820 * w /
    12481 + 10187827 / 24962000) :=
    r16raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17raw := rows.clipped (35 * a / 12) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (35 * a / 12) = (-11 * a / 12 + 2 * w) by ring] at r17raw
  have r17 : P (2 * a + 2 * w) - P (35 * a / 12) ≤ (-451 * a / 8532 + 82 * w / 711 + 2747 / 4266000)
    :=
    r17raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r18 := rows.empty (7 * a / 4) (-6 * a - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r19raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a - 12 * p + 1)
  rw [show (-7 * a - 12 * p + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 - 12 * p + 47 / 84) by ring]
    at r19raw
  have r19 : P (-7 * a - 12 * p + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-33 * a / 203 - 88 * p / 203 +
    12617 / 609000) :=
    r19raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r20raw := rows.clipped (3 * a + 5 / 42) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (3 * a + 5 / 42) = (3 * w - 5 / 42) by ring] at r20raw
  have r20 : P (3 * a + 3 * w) - P (3 * a + 5 / 42) ≤ (806 * w / 287 - 23777 / 215250) :=
    r20raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r21raw := rows.clipped (-6 * a + 1) (3 * a + 5 / 42)
  rw [show (3 * a + 5 / 42) - (-6 * a + 1) = (9 * a - 37 / 42) by ring] at r21raw
  have r21 : P (3 * a + 5 / 42) - P (-6 * a + 1) ≤ (22 * a / 21 - 1067 / 10500) :=
    r21raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r22 := rows.donor (-3 * a + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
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
  have hbound : P (37 / 84) ≤ (900610845192741799 * a / 21109191583016160 - 759119108749 * p /
    1022454160 + 2705054310496333417 * w / 13927213757070432 - 32791780891319368598627 /
    6058337984325637920000) := by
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
  exact hbound.trans_lt
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_3 (rows : O2K3Rows P a p w)
    (hlo : 49 / 500 ≤ a) (hhi : a ≤ 99 / 1000)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-3 * a + 37 / 84) (-6 * a - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-11 * a / 4 + 37 / 84) (a + 2 * w)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (-7 * a - 3 * w + 1) (-7 * a + 12 * p - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-5 * a / 2 + 37 / 84) (2 * a)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-6 * a - 3 * w + 1) (-6 * a + 12 * p - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.lip (-6 * a - 3 * w + 1) (-6 * a + 12 * p - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.mono (-6 * a + 12 * p - 6 * w + 1) (3 * a)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7 := rows.lip (-a / 3 + 37 / 84) (25 * a / 6)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r8 := rows.lip (25 * a / 6) (-a / 4 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r9 := rows.lip (-a / 4 + 37 / 84) (17 * a / 4)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r10 := rows.lip (17 * a / 4) (-5 * a - 2 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r11 := rows.lip (-5 * a - 2 * w + 1) (37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r12raw := rows.clipped (-7 * a - 3 * w + 1) (a + 2 * w)
  rw [show (a + 2 * w) - (-7 * a - 3 * w + 1) = (8 * a + 5 * w - 1) by ring] at r12raw
  have r12 : P (a + 2 * w) - P (-7 * a - 3 * w + 1) ≤ (0) :=
    r12raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r13raw := rows.clipped (-6 * a - 3 * w + 1) (2 * a + 2 * w)
  rw [show (2 * a + 2 * w) - (-6 * a - 3 * w + 1) = (8 * a + 5 * w - 1) by ring] at r13raw
  have r13 : P (2 * a + 2 * w) - P (-6 * a - 3 * w + 1) ≤ (0) :=
    r13raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a + 12 * p - 6 * w + 1)
  rw [show (-7 * a + 12 * p - 6 * w + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 + 12 * p - 6 * w +
    47 / 84) by ring] at r14raw
  have r14 : P (-7 * a + 12 * p - 6 * w + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-3165 * a / 2254 + 4220 *
    p / 1127 - 2110 * w / 1127 + 200661 / 1127000) :=
    r14raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r15raw := rows.clipped (-a / 3 + 37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (-a / 3 + 37 / 84) = (10 * a / 3 + 3 * w - 37 / 84) by ring] at r15raw
  have r15 : P (3 * a + 3 * w) - P (-a / 3 + 37 / 84) ≤ (16580 * a / 5439 + 4974 * w / 1813 - 363931
    / 906500) :=
    r15raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r16raw := rows.clipped (-6 * a + 1) (-a / 3 + 37 / 84)
  rw [show (-a / 3 + 37 / 84) - (-6 * a + 1) = (17 * a / 3 - 47 / 84) by ring] at r16raw
  have r16 : P (-a / 3 + 37 / 84) - P (-6 * a + 1) ≤ (31 * a / 21 - 217 / 1500) :=
    r16raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r17 := rows.empty (-11 * a / 4 + 37 / 84) (-6 * a - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r18raw := rows.clipped (-a / 4 + 37 / 84) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (-a / 4 + 37 / 84) = (13 * a / 4 + 3 * w - 37 / 84) by ring] at r18raw
  have r18 : P (3 * a + 3 * w) - P (-a / 4 + 37 / 84) ≤ (20813 * a / 14574 + 3202 * w / 2429 -
    2758523 / 14574000) :=
    r18raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r19 := rows.donor (-3 * a + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r20 := rows.reflect 6 (-6 * a - 6 * w + 1) (-6 * a + 1) (Or.inr rfl)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (le_of_eq (by
      norm_num only [Nat.cast_ofNat]
      ring))
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r21 := rows.growthTwo
  have r22 := rows.growthThree
  have hbound : P (37 / 84) ≤ (660999568828559 * a / 4632658905798 + 9105965718 * p / 47988787 -
    2382724152050512 * w / 60996675593007 - 35492453371580483 / 2316329452899000) := by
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
  exact hbound.trans_lt
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

private theorem k3_cell_4 (rows : O2K3Rows P a p w)
    (hlo : 99 / 1000 ≤ a) (hhi : a ≤ 25 / 252)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) < 3 / 28 := by
  have r0 := rows.mono (7 * a / 4) (-7 * a - 12 * p + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r1 := rows.mono (-5 * a / 2 + 37 / 84) (2 * a)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r2 := rows.mono (2 * a + 2 * w) (-19 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r3 := rows.mono (-19 * a / 12 + 37 / 84) (-3 * a / 2 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r4 := rows.mono (-3 * a / 2 + 37 / 84) (3 * a)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r5 := rows.lip (-6 * a + 1) (-a / 3 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r6 := rows.empty (7 * a / 4) (-8 * a / 3 + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r7raw := rows.clipped (-5 * a / 2 + 37 / 84) (-7 * a - 12 * p + 1)
  rw [show (-7 * a - 12 * p + 1) - (-5 * a / 2 + 37 / 84) = (-9 * a / 2 - 12 * p + 47 / 84) by ring]
    at r7raw
  have r7 : P (-7 * a - 12 * p + 1) - P (-5 * a / 2 + 37 / 84) ≤ (-9 * a / 7 - 24 * p / 7 + 193 /
    1176) :=
    r7raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r8raw := rows.clipped (2 * a) (-29 * a / 12 + 37 / 84)
  rw [show (-29 * a / 12 + 37 / 84) - (2 * a) = (-53 * a / 12 + 37 / 84) by ring] at r8raw
  have r8 : P (-29 * a / 12 + 37 / 84) - P (2 * a) ≤ (-53 * a / 12 + 37 / 84) :=
    r8raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r9raw := rows.clipped (-29 * a / 12 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-29 * a / 12 + 37 / 84) = (-43 * a / 12 - 6 * w + 47 / 84) by
    ring] at r9raw
  have r9 : P (-6 * a - 6 * w + 1) - P (-29 * a / 12 + 37 / 84) ≤ (0) :=
    r9raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r10raw := rows.clipped (-a / 3 + 37 / 84) (49 * a / 12)
  rw [show (49 * a / 12) - (-a / 3 + 37 / 84) = (53 * a / 12 - 37 / 84) by ring] at r10raw
  have r10 : P (49 * a / 12) - P (-a / 3 + 37 / 84) ≤ (0) :=
    r10raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r11raw := rows.clipped (-8 * a / 3 + 37 / 84) (-6 * a - 6 * w + 1)
  rw [show (-6 * a - 6 * w + 1) - (-8 * a / 3 + 37 / 84) = (-10 * a / 3 - 6 * w + 47 / 84) by ring]
    at r11raw
  have r11 : P (-6 * a - 6 * w + 1) - P (-8 * a / 3 + 37 / 84) ≤ (-68750 * a / 49083 - 41250 * w /
    16361 + 15939 / 65444) :=
    r11raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r12 := rows.empty (-8 * a / 3 + 37 / 84) (-6 * a - 6 * w + 1)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
  have r13raw := rows.clipped (49 * a / 12) (3 * a + 3 * w)
  rw [show (3 * a + 3 * w) - (49 * a / 12) = (-13 * a / 12 + 3 * w) by ring] at r13raw
  have r13 : P (3 * a + 3 * w) - P (49 * a / 12) ≤ (-287469 * a / 270356 + 199017 * w / 67589 + 351
    / 1081424) :=
    r13raw.trans (max_le
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
      (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉]))
  have r14 := rows.donor (-3 * a + 37 / 84)
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])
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
  have hbound : P (37 / 84) ≤ (4696063550180638 * a / 44052695908473 - 21443027 * p / 13279 +
    1194071381582433 * w / 2097747424213 - 3760784952941343 / 205579247572874) := by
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
  exact hbound.trans_lt
    (by linarith only [hlo, hhi, hp, hw₁, hw₂, hw₃, h₈, h₉])

/-- The four exact duals from the lower proof through the upper Lev bound. -/
private theorem final_k3_certificate (rows : O2K3Rows P a p w)
    (hlo : 3071 / 32000 ≤ a) (hhi : a ≤ 25 / 252)
    (hp : 3 / 28 - a ≤ p) (hw₁ : 3 * p ≤ w) (hw₂ : w ≤ 4 * p) (hw₃ : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 2 * w + 12 * p ≤ 1) (h₉ : 1 ≤ 9 * a + 6 * w - 12 * p) :
    P (37 / 84) < 3 / 28 := by
  rcases le_or_gt a (97 / 1000) with h | hlo
  · exact k3_cell_1 rows hlo h hp hw₁ hw₂ hw₃ h₈ h₉
  rcases le_or_gt a (49 / 500) with h | hlo
  · exact k3_cell_2 rows hlo.le h hp hw₁ hw₂ hw₃ h₈ h₉
  rcases le_or_gt a (99 / 1000) with h | hlo
  · exact k3_cell_3 rows hlo.le h hp hw₁ hw₂ hw₃ h₈ h₉
  exact k3_cell_4 rows hlo.le hhi hp hw₁ hw₂ hw₃ h₈ h₉

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}

/-- The donor floor and the non-strict profile bound supply the
consecutive triple row, including equality at the target mass. -/
private theorem final_k3_rows (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 3071 / 32000 ≤ a) (ha₂ : a ≤ 25 / 252)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3)
    (hf : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) :
    O2K3Rows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith
  have hbound := profile_le_o2_of_one_three_mid hP hclass ha₁ ha₂ D hd hk
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith
  have hw : 0 ≤ D.b - a := sub_nonneg.mpr D.b_ge
  have hspan : 3 * P (37 / 84 - 3 * a) ≤ D.b - a := by simpa [hd, hk] using D.span
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨fun u v h => sub_nonpos.mpr (profile_monotone hP.toIsProfile h),
    fun _ _ h => profile_sub_le hP.toIsProfile h, fun u v => profile_sub_le_max hP.toIsProfile u v,
    ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · intro t ht₁ ht₂
    have ht₁' : D.b ≤ t := by linarith
    apply le_antisymm (profile_monotone hP.toIsProfile ht₂)
    exact D.mass_eq.trans_le (profile_monotone hP.toIsProfile ht₁')
  · have h := o2_step_one_double_growth hP D hd hp (by linarith only [hspan, hp])
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at h
    linarith only [h]
  · have h := o2_k3_growth hP D ha hd hk hp (h := 3) (m := 3) (by norm_num) (by norm_num) le_rfl
    norm_num at h
    linarith only [h]
  · intro h u v hh hu hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · linarith only [profile_monotone hP.toIsProfile huv.le, hspan, hw]
    have hh₀ : 3 ≤ h := by omega
    have hg := o2_k3_growth hP D ha hd hk hp (m := 6) (by omega : 2 ≤ h) (by omega) (by omega)
    rw [ite_eq_right (by omega : h ≠ 2)] at hg
    push_cast [Nat.cast_sub hh₀] at hg
    have hreflect := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 0
      (bot := 6 * a) (top := 6 * a + h * (D.b - a)) (b := u) (t := v) (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg h) hw)) hu huv
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hreflect
    rw [max_eq_left (by linarith only [hlo] : 1 - (6 * a + h * (D.b - a)) - u ≤ 0),
      max_eq_left (by linarith only [hhi] : v - 1 + 6 * a ≤ 0)] at hreflect
    linarith only [hg, hreflect]
  · intro u v hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · exact sub_nonpos.mpr (profile_monotone hP.toIsProfile huv.le)
    have hk' : D.toPrefixDonor.k = 3 := hk
    have hd' : D.toPrefixDonor.d = 1 := hd
    refine o2_unit_empty hP D.toPrefixDonor hd' (h := 7) (j := 1) (by rw [hk']; norm_num)
      (by norm_num) huv ?_ ?_
    · norm_num [A10.PrefixDonor.right, hd', hk']
      linarith only [hlo]
    · norm_num [A10.PrefixDonor.left, hd', hk']
      linarith only [hhi]

/-- Three cutoffs within the purity budget require no trimming. -/
private theorem final_k3_triple (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 0 < a) {b : ℝ} (hab : a < b) (hb : b < 1)
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hbud : u + v + w ≤ 1 + 2 * a - b) :
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a := by
  have h := o2_trimmed_triple_at_donor hP h420 ha hab hb hstep
    (leastPositive_actualPeriod hP ha) hu hv hw
  rwa [max_eq_left (max_le (by linarith) (by linarith)), add_zero] at h

/-- A donor of step one and parameter three cannot reach mass three twenty-eighths. -/
theorem final_donor_13 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3)
    (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (hm : 3 / 28 ≤ P (37 / 84)) : False := by
  let s : ℝ := 37 / 84
  let p := P (s - 3 * a)
  let w := D.b - a
  change 3 / 28 - a ≤ p at hp
  change 3 / 28 ≤ P s at hm
  have ha : 0 < a := by linarith
  have hp₀ : 0 < p := by linarith
  have hW : w ≤ 37 / 84 - 4 * a := by dsimp [w]; linarith [D.b_le]
  have hspan₁ := D.span
  rw [hd, hk] at hspan₁
  norm_num at hspan₁
  change 3 * p ≤ w at hspan₁
  have hspan₂ : w ≤ 4 * p := by
    have h := D.span_hi
    norm_num [hd, hk] at h
    dsimp only [w, p, s]
    linarith only [h]
  have hab : a < D.b := by dsimp [w] at hspan₁; linarith
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 3 := hk
  have hno {h : ℕ} (hh : 6 ≤ h) :=
    D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
      (by simpa only [hk', show 2 * 3 = 6 by rfl] using hh)
      (by rw [hd']; exact one_dvd _)
      (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hleft : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    change 8 * a + 6 * w - 12 * p < 1
    linarith only [hW, hspan₂, ha₁]
  have hright : 1 < D.toPrefixDonor.right 9 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    change 1 < 9 * a + 3 * w + 12 * p
    linarith
  have h₈ := le_of_not_gt fun h => hno (h := 8) (by norm_num) ⟨hleft, h⟩
  have h₉ := le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨h, hright⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₈ h₉
  change 8 * a + 2 * w + 12 * p ≤ 1 at h₈
  change 1 ≤ 9 * a + 6 * w - 12 * p at h₉
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hbound := o2_heavy_donor_bound hP hclass ha₁.le (by linarith) hab D.b_le
    (D.actualPeriod ha) D.mass_eq.symm hstep hcap
  have htop : a ≤ 25 / 252 := by
    by_contra! h
    have htrim : 3 * (37 / 84) - 3 * a - (D.b - a) - 1 ≤ 0 := by
      change 3 * (37 / 84) - 3 * a - w - 1 ≤ 0
      linarith
    rw [max_eq_left htrim] at hbound
    change P s ≤ 37 / 168 - 13 * a / 12 - w / 6 + 0 / 6 at hbound
    linarith
  rcases le_or_gt a (3071 / 32000) with hlow | hlow
  swap
  · have rows := final_k3_rows hP hclass hlow.le htop D hd hk hp
    exact hm.not_gt (final_k3_certificate rows hlow.le htop hp hspan₁ hspan₂ hW h₈ h₉)
  have hs : s = 37 / 84 := rfl
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hs₀ : 0 ≤ s := by rw [hs]; norm_num
  have hsa : 0 ≤ s - a := by rw [hs]; linarith only [ha₂]
  have htriple := final_k3_triple hP h420 ha hab (by linarith [D.b_le]) hstep
    (u := s) (v := s) (w := D.b) hs₀ hs₀ (by linarith [D.b_ge]) (by linarith)
  have hmiddle := final_k3_triple hP h420 ha hab (by linarith [D.b_le]) hstep
    (u := s - a) (v := s - a) (w := s - a) hsa hsa hsa (by linarith)
  have hword := o2_k3_word_four hP hclass ha D hd hk hp₀ (u := s - 2 * a) (v := s - a)
    (by linarith) (by linarith) (by
      rw [hs]
      linarith only [ha₁])
  have hwz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (D.b - a) (by
    linarith)
  have hpb : P D.b = p := D.mass_eq.symm
  simp only [windowMass, hpb, hwz, sub_zero, show s - a - a = s - 2 * a by ring,
    show s - 2 * a - a = s - 3 * a by ring] at htriple hmiddle hword
  have hsum : P s ≤ 19 * a / 18 + p / 2 := by
    change 3 * (P (s - 2 * a) - p) + (P (s - a) - P (s - 2 * a)) ≤ a at hword
    linarith only [htriple, hmiddle, hword]
  linarith only [hsum, hm, hlow, h₈, h₉]

end Erdos361.Reciprocal
