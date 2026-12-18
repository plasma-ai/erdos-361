module

public import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The localized upper small-donor cover

Every positive part is bounded by its secant on the scale interval.
-/

@[expose] public section

namespace Erdos361.Row6

variable {P : ℝ → ℝ} {a : ℝ}

private theorem upper_cell_1 (rows : O2UpperRows P a)
    (hlo : 3179 / 30000 ≤ a) (hhi : a ≤ 637 / 6000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-16 * a / 3 + 1) (-7 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r1 := rows.lip (-7 * a / 6 + 47 / 84) (37 / 84) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-10 * a + 89 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-22 * a / 3 + 1) (-13 * a / 6 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-22 * a / 3 + 1) - a = (-25 * a / 3 + 1) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r2raw
  rw [show (-22 * a / 3 + 1) + (-13 * a / 6 + 47 / 84) - (1 + a) / 2 = (-10 * a + 89 / 84) by ring] at r2raw
  have r2 : 1 * (P (-22 * a / 3 + 1) - P (-25 * a / 3 + 1)) + 1 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (-10 * a + 89 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-19 * a / 6 + 47 / 84) (-19 * a / 3 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring,
    show (-19 * a / 3 + 1) - a = (-22 * a / 3 + 1) by ring] at r3raw
  rw [show (-19 * a / 6 + 47 / 84) + (-19 * a / 3 + 1) - (1 + a) / 2 = (-10 * a + 89 / 84) by ring] at r3raw
  have r3 : 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) + 1 * (P (-19 * a / 3 + 1) - P (-22 * a / 3 + 1)) ≤ (a / 2) := by
    linarith only [r3raw, r3m]
  have r4m : max (0 : ℝ) (-35 * a / 6 + 13 / 21) ≤ (-1145 * a / 252 + 20839 / 43200) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.pair (-19 * a / 6 + 47 / 84) (-13 * a / 6 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r4raw
  rw [show (-19 * a / 6 + 47 / 84) + (-13 * a / 6 + 47 / 84) - (1 + a) / 2 = (-35 * a / 6 + 13 / 21) by ring] at r4raw
  have r4 : 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) + 1 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (-1019 * a / 252 + 20839 / 43200) := by
    linarith only [r4raw, r4m]
  have r5m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring] at r5raw
  rw [show repeatedSlotCost a 1 (-19 * a / 6 + 47 / 84) (37 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r5raw
  have r5 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r5raw, r5m]
  have r6m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r6raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r6raw
  have r6 : 2 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r6raw, r6m]
  have r7m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r7raw
  rw [show repeatedSlotCost a 2 (-13 * a / 6 + 47 / 84) (37 / 84) a = (-6 * a + 47 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r7raw
  have r7 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 4 + 47 / 504) := by
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-65 * a / 9 + 37 / 42) ≤ (-65 * a / 9 + 37 / 42) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := rows.repeated 2 (-a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-16 * a / 3 + 1) - a = (-19 * a / 3 + 1) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r8raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-16 * a / 3 + 1) a = (-65 * a / 9 + 37 / 42) by
    unfold repeatedSlotCost
    push_cast
    ring] at r8raw
  have r8 : 1 * (P (-16 * a / 3 + 1) - P (-19 * a / 3 + 1)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (7 * a / 72 + 37 / 336) := by
    linarith only [r8raw, r8m]
  have r9m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r9raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-40 * a / 9 + 37 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r9raw
  have r9 : 1 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (4 * a / 9 + 37 / 504) := by
    linarith only [r9raw, r9m]
  have r10 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r11 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (294482933 / 2753956800) := by
    linear_combination (919 / 6505 : ℝ) * r0 +
      (5 / 7 : ℝ) * r1 +
      (919 / 6505 : ℝ) * r2 +
      (919 / 6505 : ℝ) * r3 +
      (413 / 1301 : ℝ) * r4 +
      (4 / 35 : ℝ) * r5 +
      (2 / 7 : ℝ) * r6 +
      (2 / 35 : ℝ) * r7 +
      (919 / 6505 : ℝ) * r8 +
      (72 / 45535 : ℝ) * r9 +
      (919 / 6505 : ℝ) * r10 +
      (26092 / 45535 : ℝ) * r11 +
      (2 / 7 : ℝ) * r12
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_2 (rows : O2UpperRows P a)
    (hlo : 637 / 6000 ≤ a) (hhi : a ≤ 3191 / 30000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-7 * a / 6 + 47 / 84) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (-1315 * a / 504 + 839233 / 3024000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-25 * a / 12 + 37 / 84) - a = (-37 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r1raw
  rw [show (-25 * a / 12 + 37 / 84) + (-a + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r1raw
  have r1 : 1 * (P (-25 * a / 12 + 37 / 84) - P (-37 * a / 12 + 37 / 84)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (-1063 * a / 504 + 839233 / 3024000) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-35 * a / 6 + 13 / 21) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-19 * a / 6 + 47 / 84) (-13 * a / 6 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r2raw
  rw [show (-19 * a / 6 + 47 / 84) + (-13 * a / 6 + 47 / 84) - (1 + a) / 2 = (-35 * a / 6 + 13 / 21) by ring] at r2raw
  have r2 : 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) + 1 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (-1315 * a / 504 + 839233 / 3024000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-13 * a / 12 + 37 / 84) - a = (-25 * a / 12 + 37 / 84) by ring] at r3raw
  rw [show (-2 * a + 37 / 84) + (-13 * a / 12 + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r3raw
  have r3 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-13 * a / 12 + 37 / 84) - P (-25 * a / 12 + 37 / 84)) ≤ (-1063 * a / 504 + 839233 / 3024000) := by
    linarith only [r3raw, r3m]
  have r4 := rows.reflect 5 (-5 * a + 47 / 84) (-59 * a / 12 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-59 * a / 12 + 47 / 84) = (-a / 12 + 37 / 84) by
        push_cast
        ring] at r4
  have r5m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring] at r5raw
  rw [show repeatedSlotCost a 1 (-19 * a / 6 + 47 / 84) (37 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r5raw
  have r5 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r5raw, r5m]
  have r6m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r6raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) a = (-37 * a / 12 + 8 / 21) by
    unfold repeatedSlotCost
    push_cast
    ring] at r6raw
  have r6 : 2 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (59 * a / 96 + 1 / 21) := by
    linarith only [r6raw, r6m]
  have r7m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r7raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r7raw
  have r7 : 2 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r8raw
  rw [show repeatedSlotCost a 2 (-13 * a / 6 + 47 / 84) (37 / 84) a = (-6 * a + 47 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r8raw
  have r8 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 4 + 47 / 504) := by
    linarith only [r8raw, r8m]
  have r9m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r9raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-a / 12 + 37 / 84) a = (-67 * a / 18 + 32 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r9raw
  have r9 : 1 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (77 * a / 144 + 4 / 63) := by
    linarith only [r9raw, r9m]
  have r10m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10 : P (-5 * a + 47 / 84) ≤ (0) := by
    have h := rows.site (-5 * a + 47 / 84)
    rw [show (-5 * a + 47 / 84) - a = (-6 * a + 47 / 84) by ring] at h
    exact h.trans r10m
  have r11 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r12 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r13 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (32362942043 / 302914080000) := by
    linear_combination (8272 / 16695 : ℝ) * r0 +
      (3653 / 28620 : ℝ) * r1 +
      (4933 / 14310 : ℝ) * r2 +
      (3653 / 28620 : ℝ) * r3 +
      (3653 / 28620 : ℝ) * r4 +
      (15101 / 100170 : ℝ) * r5 +
      (151 / 100170 : ℝ) * r6 +
      (4136 / 16695 : ℝ) * r7 +
      (15101 / 200340 : ℝ) * r8 +
      (24967 / 200340 : ℝ) * r9 +
      (3653 / 28620 : ℝ) * r10 +
      (3653 / 28620 : ℝ) * r11 +
      (3653 / 28620 : ℝ) * r12 +
      (8272 / 16695 : ℝ) * r13 +
      (15101 / 40068 : ℝ) * r14
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_3 (rows : O2UpperRows P a)
    (hlo : 3191 / 30000 ≤ a) (hhi : a ≤ 3197 / 30000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.monotone (-3 * a + 47 / 84) (-11 * a / 6 + 37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-25 * a / 12 + 37 / 84) - a = (-37 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r1raw
  rw [show (-25 * a / 12 + 37 / 84) + (-a + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r1raw
  have r1 : 1 * (P (-25 * a / 12 + 37 / 84) - P (-37 * a / 12 + 37 / 84)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (-1139 * a / 252 + 3641383 / 7560000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-22 * a / 3 + 1) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-22 * a / 3 + 1) - a = (-25 * a / 3 + 1) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r2raw
  rw [show (-22 * a / 3 + 1) + (-a + 37 / 84) - (1 + a) / 2 = (-53 * a / 6 + 79 / 84) by ring] at r2raw
  have r2 : 1 * (P (-22 * a / 3 + 1) - P (-25 * a / 3 + 1)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (-1013 * a / 252 + 3641383 / 7560000) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-13 * a / 12 + 37 / 84) - a = (-25 * a / 12 + 37 / 84) by ring] at r3raw
  rw [show (-2 * a + 37 / 84) + (-13 * a / 12 + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r3raw
  have r3 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-13 * a / 12 + 37 / 84) - P (-25 * a / 12 + 37 / 84)) ≤ (a / 2) := by
    linarith only [r3raw, r3m]
  have r4m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (-1139 * a / 252 + 3641383 / 7560000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.pair (-2 * a + 37 / 84) (-19 * a / 3 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-19 * a / 3 + 1) - a = (-22 * a / 3 + 1) by ring] at r4raw
  rw [show (-2 * a + 37 / 84) + (-19 * a / 3 + 1) - (1 + a) / 2 = (-53 * a / 6 + 79 / 84) by ring] at r4raw
  have r4 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-19 * a / 3 + 1) - P (-22 * a / 3 + 1)) ≤ (-1013 * a / 252 + 3641383 / 7560000) := by
    linarith only [r4raw, r4m]
  have r5 := rows.reflect 3 (-3 * a + 47 / 84) (-11 * a / 6 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((3 : ℕ) : ℝ) * a - (-3 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((3 : ℕ) : ℝ) * a - (-11 * a / 6 + 37 / 84) = (-7 * a / 6 + 47 / 84) by
        push_cast
        ring] at r5
  have r6 := rows.reflect 5 (-5 * a + 47 / 84) (a / 3) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (a / 3) = (-16 * a / 3 + 1) by
        push_cast
        ring] at r6
  have r7 := rows.reflect 5 (-23 * a / 6 + 37 / 84) (-59 * a / 12 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-23 * a / 6 + 37 / 84) = (-7 * a / 6 + 47 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-59 * a / 12 + 47 / 84) = (-a / 12 + 37 / 84) by
        push_cast
        ring] at r7
  have r8m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring] at r8raw
  rw [show repeatedSlotCost a 1 (-19 * a / 6 + 47 / 84) (37 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r8raw
  have r8 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r8raw, r8m]
  have r9m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r9raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) a = (-37 * a / 12 + 8 / 21) by
    unfold repeatedSlotCost
    push_cast
    ring] at r9raw
  have r9 : 2 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (59 * a / 96 + 1 / 21) := by
    linarith only [r9raw, r9m]
  have r10m : max (0 : ℝ) (-25 * a / 3 + 79 / 84) ≤ (-25 * a / 3 + 79 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10raw := rows.repeated 1 (-2 * a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-16 * a / 3 + 1) - a = (-19 * a / 3 + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r10raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-16 * a / 3 + 1) a = (-25 * a / 3 + 79 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r10raw
  have r10 : 2 * (P (-16 * a / 3 + 1) - P (-19 * a / 3 + 1)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (-a / 24 + 79 / 672) := by
    linarith only [r10raw, r10m]
  have r11m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11raw := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r11raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r11raw
  have r11 : 2 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r11raw, r11m]
  have r12m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12raw := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r12raw
  rw [show repeatedSlotCost a 2 (-13 * a / 6 + 47 / 84) (37 / 84) a = (-6 * a + 47 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r12raw
  have r12 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 4 + 47 / 504) := by
    linarith only [r12raw, r12m]
  have r13m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13raw := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r13raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-a / 12 + 37 / 84) a = (-67 * a / 18 + 32 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r13raw
  have r13 : 1 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (77 * a / 144 + 4 / 63) := by
    linarith only [r13raw, r13m]
  have r14m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r14 : P (-5 * a + 47 / 84) ≤ (0) := by
    have h := rows.site (-5 * a + 47 / 84)
    rw [show (-5 * a + 47 / 84) - a = (-6 * a + 47 / 84) by ring] at h
    exact h.trans r14m
  have r15m : max (0 : ℝ) (-29 * a / 6 + 37 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r15 : P (-23 * a / 6 + 37 / 84) ≤ (0) := by
    have h := rows.site (-23 * a / 6 + 37 / 84)
    rw [show (-23 * a / 6 + 37 / 84) - a = (-29 * a / 6 + 37 / 84) by ring] at h
    exact h.trans r15m
  have r16 := rows.nonneg (a / 3)
  have r17 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r18 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r20 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r21 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (13415434939 / 125518680000) := by
    linear_combination (13845 / 33206 : ℝ) * r0 +
      (36019 / 166030 : ℝ) * r1 +
      (1379 / 16603 : ℝ) * r2 +
      (36019 / 166030 : ℝ) * r3 +
      (1379 / 16603 : ℝ) * r4 +
      (13845 / 33206 : ℝ) * r5 +
      (1379 / 16603 : ℝ) * r6 +
      (36019 / 166030 : ℝ) * r7 +
      (1 / 5 : ℝ) * r8 +
      (4854 / 83015 : ℝ) * r9 +
      (1379 / 33206 : ℝ) * r10 +
      (1 / 10 : ℝ) * r11 +
      (1 / 10 : ℝ) * r12 +
      (1 / 10 : ℝ) * r13 +
      (1379 / 16603 : ℝ) * r14 +
      (36019 / 166030 : ℝ) * r15 +
      (1379 / 16603 : ℝ) * r16 +
      (36019 / 166030 : ℝ) * r17 +
      (36019 / 166030 : ℝ) * r18 +
      (1379 / 16603 : ℝ) * r19 +
      (1 / 5 : ℝ) * r20 +
      (1 / 2 : ℝ) * r21
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_4 (rows : O2UpperRows P a)
    (hlo : 3197 / 30000 ≤ a) (hhi : a ≤ 3203 / 30000) : P (37 / 84) ≤ 3 / 28 := by
  have r0m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (-22 * a / 3 + 1) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-22 * a / 3 + 1) - a = (-25 * a / 3 + 1) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r0raw
  rw [show (-22 * a / 3 + 1) + (-a + 37 / 84) - (1 + a) / 2 = (-53 * a / 6 + 79 / 84) by ring] at r0raw
  have r0 : 1 * (P (-22 * a / 3 + 1) - P (-25 * a / 3 + 1)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-25 * a / 12 + 37 / 84) - a = (-37 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r1raw
  rw [show (-25 * a / 12 + 37 / 84) + (-a + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r1raw
  have r1 : 1 * (P (-25 * a / 12 + 37 / 84) - P (-37 * a / 12 + 37 / 84)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-2 * a + 37 / 84) (-19 * a / 3 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-19 * a / 3 + 1) - a = (-22 * a / 3 + 1) by ring] at r2raw
  rw [show (-2 * a + 37 / 84) + (-19 * a / 3 + 1) - (1 + a) / 2 = (-53 * a / 6 + 79 / 84) by ring] at r2raw
  have r2 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-19 * a / 3 + 1) - P (-22 * a / 3 + 1)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-13 * a / 12 + 37 / 84) - a = (-25 * a / 12 + 37 / 84) by ring] at r3raw
  rw [show (-2 * a + 37 / 84) + (-13 * a / 12 + 37 / 84) - (1 + a) / 2 = (-43 * a / 12 + 8 / 21) by ring] at r3raw
  have r3 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-13 * a / 12 + 37 / 84) - P (-25 * a / 12 + 37 / 84)) ≤ (a / 2) := by
    linarith only [r3raw, r3m]
  have r4 := rows.reflect 5 (-5 * a + 47 / 84) (-109 * a / 12 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-109 * a / 12 + 1) = (49 * a / 12) by
        push_cast
        ring] at r4
  have r5 := rows.reflect 5 (-5 * a + 47 / 84) (-59 * a / 12 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-59 * a / 12 + 47 / 84) = (-a / 12 + 37 / 84) by
        push_cast
        ring] at r5
  have r6 := rows.reflect 5 (-109 * a / 12 + 1) (a / 3) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-109 * a / 12 + 1) = (49 * a / 12) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (a / 3) = (-16 * a / 3 + 1) by
        push_cast
        ring] at r6
  have r7m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := rows.repeated 1 (25 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (25 * a / 12) - a = (13 * a / 12) by ring] at r7raw
  rw [show repeatedSlotCost a 1 (25 * a / 12) (37 / 84) a = (13 * a / 12 - 5 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r7raw
  have r7 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (25 * a / 12) - P (13 * a / 12)) ≤ (109 * a / 96 - 5 / 672) := by
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r8raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) a = (-37 * a / 12 + 8 / 21) by
    unfold repeatedSlotCost
    push_cast
    ring] at r8raw
  have r8 : 2 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (59 * a / 96 + 1 / 21) := by
    linarith only [r8raw, r8m]
  have r9m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (49 * a / 12) - a = (37 * a / 12) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r9raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (49 * a / 12) a = (13 * a / 12 - 5 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r9raw
  have r9 : 2 * (P (49 * a / 12) - P (37 * a / 12)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (109 * a / 96 - 5 / 672) := by
    linarith only [r9raw, r9m]
  have r10m : max (0 : ℝ) (9 * a / 2 - 47 / 126) ≤ (9 * a / 2 - 47 / 126) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10raw := rows.repeated 2 (37 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (37 * a / 12) - a = (25 * a / 12) by ring] at r10raw
  rw [show repeatedSlotCost a 2 (37 * a / 12) (37 / 84) a = (9 * a / 2 - 47 / 126) by
    unfold repeatedSlotCost
    push_cast
    ring] at r10raw
  have r10 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (37 * a / 12) - P (25 * a / 12)) ≤ (25 * a / 16 - 47 / 1008) := by
    linarith only [r10raw, r10m]
  have r11m : max (0 : ℝ) (-65 * a / 9 + 37 / 42) ≤ (-65 * a / 9 + 37 / 42) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11raw := rows.repeated 2 (-a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-16 * a / 3 + 1) - a = (-19 * a / 3 + 1) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r11raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-16 * a / 3 + 1) a = (-65 * a / 9 + 37 / 42) by
    unfold repeatedSlotCost
    push_cast
    ring] at r11raw
  have r11 : 1 * (P (-16 * a / 3 + 1) - P (-19 * a / 3 + 1)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (7 * a / 72 + 37 / 336) := by
    linarith only [r11raw, r11m]
  have r12m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12raw := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-a / 12 + 37 / 84) - a = (-13 * a / 12 + 37 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r12raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-a / 12 + 37 / 84) a = (-67 * a / 18 + 32 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r12raw
  have r12 : 1 * (P (-a / 12 + 37 / 84) - P (-13 * a / 12 + 37 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (77 * a / 144 + 4 / 63) := by
    linarith only [r12raw, r12m]
  have r13m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13 : P (-5 * a + 47 / 84) ≤ (0) := by
    have h := rows.site (-5 * a + 47 / 84)
    rw [show (-5 * a + 47 / 84) - a = (-6 * a + 47 / 84) by ring] at h
    exact h.trans r13m
  have r14 := rows.nonneg (-109 * a / 12 + 1)
  have r15 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r16 := rows.nonneg (a / 3)
  have r17 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r18 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r20 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (27151 / 254016) := by
    linear_combination (547 / 6930 : ℝ) * r0 +
      (766 / 3465 : ℝ) * r1 +
      (547 / 6930 : ℝ) * r2 +
      (766 / 3465 : ℝ) * r3 +
      (1933 / 6930 : ℝ) * r4 +
      (766 / 3465 : ℝ) * r5 +
      (547 / 6930 : ℝ) * r6 +
      (1 / 5 : ℝ) * r7 +
      (1 / 10 : ℝ) * r8 +
      (1 / 10 : ℝ) * r9 +
      (1 / 10 : ℝ) * r10 +
      (547 / 6930 : ℝ) * r11 +
      (73 / 3465 : ℝ) * r12 +
      (1 / 2 : ℝ) * r13 +
      (1 / 5 : ℝ) * r14 +
      (766 / 3465 : ℝ) * r15 +
      (547 / 6930 : ℝ) * r16 +
      (547 / 6930 : ℝ) * r17 +
      (766 / 3465 : ℝ) * r18 +
      (1 / 5 : ℝ) * r19 +
      (1 / 2 : ℝ) * r20
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_5 (rows : O2UpperRows P a)
    (hlo : 3203 / 30000 ≤ a) (hhi : a ≤ 3209 / 30000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (49 * a / 12) (-21 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r1 := rows.lip (-21 * a / 4 + 1) (37 / 84) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-119 * a / 12 + 89 / 84) ≤ (-1901 * a / 504 + 6100309 / 15120000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-19 * a / 6 + 47 / 84) (-25 * a / 4 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring,
    show (-25 * a / 4 + 1) - a = (-29 * a / 4 + 1) by ring] at r2raw
  rw [show (-19 * a / 6 + 47 / 84) + (-25 * a / 4 + 1) - (1 + a) / 2 = (-119 * a / 12 + 89 / 84) by ring] at r2raw
  have r2 : 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) + 1 * (P (-25 * a / 4 + 1) - P (-29 * a / 4 + 1)) ≤ (-1649 * a / 504 + 6100309 / 15120000) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (-119 * a / 12 + 89 / 84) ≤ (-1901 * a / 504 + 6100309 / 15120000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-29 * a / 4 + 1) (-13 * a / 6 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-29 * a / 4 + 1) - a = (-33 * a / 4 + 1) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r3raw
  rw [show (-29 * a / 4 + 1) + (-13 * a / 6 + 47 / 84) - (1 + a) / 2 = (-119 * a / 12 + 89 / 84) by ring] at r3raw
  have r3 : 1 * (P (-29 * a / 4 + 1) - P (-33 * a / 4 + 1)) + 1 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (-1649 * a / 504 + 6100309 / 15120000) := by
    linarith only [r3raw, r3m]
  have r4m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (-14 * a / 3 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.pair (-29 * a / 4 + 1) (37 * a / 12) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-29 * a / 4 + 1) - a = (-33 * a / 4 + 1) by ring,
    show (37 * a / 12) - a = (25 * a / 12) by ring] at r4raw
  rw [show (-29 * a / 4 + 1) + (37 * a / 12) - (1 + a) / 2 = (-14 * a / 3 + 1 / 2) by ring] at r4raw
  have r4 : 1 * (P (-29 * a / 4 + 1) - P (-33 * a / 4 + 1)) + 1 * (P (37 * a / 12) - P (25 * a / 12)) ≤ (-25 * a / 6 + 1 / 2) := by
    linarith only [r4raw, r4m]
  have r5 := rows.reflect 5 (-5 * a + 47 / 84) (-23 * a / 6 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-23 * a / 6 + 37 / 84) = (-7 * a / 6 + 47 / 84) by
        push_cast
        ring] at r5
  have r6m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := rows.repeated 1 (25 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (25 * a / 12) - a = (13 * a / 12) by ring] at r6raw
  rw [show repeatedSlotCost a 1 (25 * a / 12) (37 / 84) a = (13 * a / 12 - 5 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r6raw
  have r6 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (25 * a / 12) - P (13 * a / 12)) ≤ (109 * a / 96 - 5 / 672) := by
    linarith only [r6raw, r6m]
  have r7m : max (0 : ℝ) (-113 * a / 12 + 89 / 84) ≤ (-113 * a / 12 + 89 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := rows.repeated 1 (-29 * a / 4 + 1) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-29 * a / 4 + 1) - a = (-33 * a / 4 + 1) by ring] at r7raw
  rw [show repeatedSlotCost a 1 (-29 * a / 4 + 1) (-7 * a / 6 + 47 / 84) a = (-113 * a / 12 + 89 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r7raw
  have r7 : 2 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 1 * (P (-29 * a / 4 + 1) - P (-33 * a / 4 + 1)) ≤ (-17 * a / 96 + 89 / 672) := by
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-27 * a / 2 + 3 / 2) ≤ (-27 * a / 2 + 3 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := rows.repeated 1 (-29 * a / 4 + 1) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-21 * a / 4 + 1) - a = (-25 * a / 4 + 1) by ring,
    show (-29 * a / 4 + 1) - a = (-33 * a / 4 + 1) by ring] at r8raw
  rw [show repeatedSlotCost a 1 (-29 * a / 4 + 1) (-21 * a / 4 + 1) a = (-27 * a / 2 + 3 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r8raw
  have r8 : 2 * (P (-21 * a / 4 + 1) - P (-25 * a / 4 + 1)) + 1 * (P (-29 * a / 4 + 1) - P (-33 * a / 4 + 1)) ≤ (-11 * a / 16 + 3 / 16) := by
    linarith only [r8raw, r8m]
  have r9m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (49 * a / 12) - a = (37 * a / 12) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r9raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (49 * a / 12) a = (13 * a / 12 - 5 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r9raw
  have r9 : 2 * (P (49 * a / 12) - P (37 * a / 12)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (109 * a / 96 - 5 / 672) := by
    linarith only [r9raw, r9m]
  have r10m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10raw := rows.repeated 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-21 * a / 4 + 1) - a = (-25 * a / 4 + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r10raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) a = (-33 * a / 4 + 79 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r10raw
  have r10 : 2 * (P (-21 * a / 4 + 1) - P (-25 * a / 4 + 1)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (-a / 32 + 79 / 672) := by
    linarith only [r10raw, r10m]
  have r11m : max (0 : ℝ) (-85 * a / 6 + 205 / 126) ≤ (-85 * a / 6 + 205 / 126) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11raw := rows.repeated 2 (-25 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-25 * a / 4 + 1) - a = (-29 * a / 4 + 1) by ring] at r11raw
  rw [show repeatedSlotCost a 2 (-25 * a / 4 + 1) (37 / 84) a = (-85 * a / 6 + 205 / 126) by
    unfold repeatedSlotCost
    push_cast
    ring] at r11raw
  have r11 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (-25 * a / 4 + 1) - P (-29 * a / 4 + 1)) ≤ (-37 * a / 48 + 205 / 1008) := by
    linarith only [r11raw, r11m]
  have r12m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12raw := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r12raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-40 * a / 9 + 37 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r12raw
  have r12 : 1 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (4 * a / 9 + 37 / 504) := by
    linarith only [r12raw, r12m]
  have r13m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13 : P (-5 * a + 47 / 84) ≤ (0) := by
    have h := rows.site (-5 * a + 47 / 84)
    rw [show (-5 * a + 47 / 84) - a = (-6 * a + 47 / 84) by ring] at h
    exact h.trans r13m
  have r14 := rows.nonneg (-23 * a / 6 + 37 / 84)
  have r15 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r16 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r17 := rows.donor (-33 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (1106566054463 / 10418247000000) := by
    linear_combination (79931 / 1378075 : ℝ) * r0 +
      (28572 / 55123 : ℝ) * r1 +
      (373457 / 1378075 : ℝ) * r2 +
      (373457 / 1378075 : ℝ) * r3 +
      (79931 / 1378075 : ℝ) * r4 +
      (373457 / 1378075 : ℝ) * r5 +
      (79931 / 1378075 : ℝ) * r6 +
      (114149 / 1378075 : ℝ) * r7 +
      (66832 / 1378075 : ℝ) * r8 +
      (79931 / 2756150 : ℝ) * r9 +
      (100141 / 551230 : ℝ) * r10 +
      (130456 / 1378075 : ℝ) * r11 +
      (145159 / 1378075 : ℝ) * r12 +
      (373457 / 1378075 : ℝ) * r13 +
      (373457 / 1378075 : ℝ) * r14 +
      (373457 / 1378075 : ℝ) * r15 +
      (79931 / 1378075 : ℝ) * r16 +
      (634369 / 1378075 : ℝ) * r17 +
      (290318 / 1378075 : ℝ) * r18
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_6 (rows : O2UpperRows P a)
    (hlo : 3209 / 30000 ≤ a) (hhi : a ≤ 643 / 6000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (-21 * a / 4 + 1) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (14 * a / 3 - 1 / 2) ≤ (5 * a / 9 - 3209 / 54000) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (25 * a / 12) (37 * a / 12) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (25 * a / 12) - a = (13 * a / 12) by ring,
    show (37 * a / 12) - a = (25 * a / 12) by ring] at r1raw
  rw [show (25 * a / 12) + (37 * a / 12) - (1 + a) / 2 = (14 * a / 3 - 1 / 2) by ring] at r1raw
  have r1 : 1 * (P (25 * a / 12) - P (13 * a / 12)) + 1 * (P (37 * a / 12) - P (25 * a / 12)) ≤ (19 * a / 18 - 3209 / 54000) := by
    linarith only [r1raw, r1m]
  have r2 := rows.reflect 5 (-5 * a + 47 / 84) (-109 * a / 12 + 1) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-5 * a + 47 / 84) = (37 / 84) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-109 * a / 12 + 1) = (49 * a / 12) by
        push_cast
        ring] at r2
  have r3m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.repeated 1 (-29 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-29 * a / 4 + 1) - a = (-33 * a / 4 + 1) by ring] at r3raw
  rw [show repeatedSlotCost a 1 (-29 * a / 4 + 1) (37 / 84) a = (-33 * a / 4 + 79 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r3raw
  have r3 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (-29 * a / 4 + 1) - P (-33 * a / 4 + 1)) ≤ (-a / 32 + 79 / 672) := by
    linarith only [r3raw, r3m]
  have r4m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (49 * a / 12) - a = (37 * a / 12) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r4raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (49 * a / 12) a = (13 * a / 12 - 5 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r4raw
  have r4 : 2 * (P (49 * a / 12) - P (37 * a / 12)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (109 * a / 96 - 5 / 672) := by
    linarith only [r4raw, r4m]
  have r5m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := rows.repeated 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-21 * a / 4 + 1) - a = (-25 * a / 4 + 1) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r5raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) a = (-33 * a / 4 + 79 / 84) by
    unfold repeatedSlotCost
    push_cast
    ring] at r5raw
  have r5 : 2 * (P (-21 * a / 4 + 1) - P (-25 * a / 4 + 1)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (-a / 32 + 79 / 672) := by
    linarith only [r5raw, r5m]
  have r6m : max (0 : ℝ) (-85 * a / 6 + 205 / 126) ≤ (-85 * a / 6 + 205 / 126) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := rows.repeated 2 (-25 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-25 * a / 4 + 1) - a = (-29 * a / 4 + 1) by ring] at r6raw
  rw [show repeatedSlotCost a 2 (-25 * a / 4 + 1) (37 / 84) a = (-85 * a / 6 + 205 / 126) by
    unfold repeatedSlotCost
    push_cast
    ring] at r6raw
  have r6 : 1 * (P (37 / 84) - P (-a + 37 / 84)) + 2 * (P (-25 * a / 4 + 1) - P (-29 * a / 4 + 1)) ≤ (-37 * a / 48 + 205 / 1008) := by
    linarith only [r6raw, r6m]
  have r7m : max (0 : ℝ) (-17 * a / 18 + 3 / 14) ≤ (-17 * a / 18 + 3 / 14) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := rows.repeated 2 (-a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (49 * a / 12) - a = (37 * a / 12) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r7raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (49 * a / 12) a = (-17 * a / 18 + 3 / 14) by
    unfold repeatedSlotCost
    push_cast
    ring] at r7raw
  have r7 : 1 * (P (49 * a / 12) - P (37 * a / 12)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (127 * a / 144 + 3 / 112) := by
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 : P (-5 * a + 47 / 84) ≤ (0) := by
    have h := rows.site (-5 * a + 47 / 84)
    rw [show (-5 * a + 47 / 84) - a = (-6 * a + 47 / 84) by ring] at h
    exact h.trans r8m
  have r9 := rows.nonneg (-109 * a / 12 + 1)
  have r10 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r11 := rows.donor (-33 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (-497 * a / 360 + 2237143 / 8820000) := by
    linear_combination (4 / 35 : ℝ) * r0 +
      (3 / 5 : ℝ) * r1 +
      (3 / 5 : ℝ) * r2 +
      (4 / 35 : ℝ) * r3 +
      (8 / 35 : ℝ) * r4 +
      (2 / 35 : ℝ) * r5 +
      (2 / 35 : ℝ) * r6 +
      (1 / 7 : ℝ) * r7 +
      (3 / 5 : ℝ) * r8 +
      (3 / 5 : ℝ) * r9 +
      (3 / 5 : ℝ) * r10 +
      (4 / 35 : ℝ) * r11 +
      (2 / 7 : ℝ) * r12
  exact hbound.trans (by linarith only [hlo, hhi])

private theorem upper_cell_7 (rows : O2UpperRows P a)
    (hlo : 643 / 6000 ≤ a) (hhi : a ≤ 3221 / 30000) : P (37 / 84) ≤ 3 / 28 := by
  have r0 := rows.lip (49 * a / 12) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-19 * a / 6 + 47 / 84) (-a + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-19 * a / 6 + 47 / 84) - a = (-25 * a / 6 + 47 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r1raw
  rw [show (-19 * a / 6 + 47 / 84) + (-a + 37 / 84) - (1 + a) / 2 = (-14 * a / 3 + 1 / 2) by ring] at r1raw
  have r1 : 1 * (P (-19 * a / 6 + 47 / 84) - P (-25 * a / 6 + 47 / 84)) + 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (-2 * a + 37 / 84) (-13 * a / 6 + 47 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (-13 * a / 6 + 47 / 84) - a = (-19 * a / 6 + 47 / 84) by ring] at r2raw
  rw [show (-2 * a + 37 / 84) + (-13 * a / 6 + 47 / 84) - (1 + a) / 2 = (-14 * a / 3 + 1 / 2) by ring] at r2raw
  have r2 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (-13 * a / 6 + 47 / 84) - P (-19 * a / 6 + 47 / 84)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3 := rows.reflect 5 (-109 * a / 12 + 1) (-23 * a / 6 + 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - ((5 : ℕ) : ℝ) * a - (-109 * a / 12 + 1) = (49 * a / 12) by
        push_cast
        ring,
      show 1 - ((5 : ℕ) : ℝ) * a - (-23 * a / 6 + 37 / 84) = (-7 * a / 6 + 47 / 84) by
        push_cast
        ring] at r3
  have r4m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r4raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-25 * a / 6 + 1 / 2) by
    unfold repeatedSlotCost
    push_cast
    ring] at r4raw
  have r4 : 2 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (23 * a / 48 + 1 / 16) := by
    linarith only [r4raw, r4m]
  have r5m : max (0 : ℝ) (-3 * a + 8 / 21) ≤ (-3 * a + 8 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := rows.repeated 1 (-2 * a + 37 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by norm_num)
  simp only [windowMass,
    show (37 / 84) - a = (-a + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r5raw
  rw [show repeatedSlotCost a 1 (-2 * a + 37 / 84) (37 / 84) a = (-3 * a + 8 / 21) by
    unfold repeatedSlotCost
    push_cast
    ring] at r5raw
  have r5 : 2 * (P (37 / 84) - P (-a + 37 / 84)) + 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) ≤ (5 * a / 8 + 1 / 21) := by
    linarith only [r5raw, r5m]
  have r6m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by
      norm_num
      linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  simp only [windowMass,
    show (-7 * a / 6 + 47 / 84) - a = (-13 * a / 6 + 47 / 84) by ring,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring] at r6raw
  rw [show repeatedSlotCost a 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) a = (-40 * a / 9 + 37 / 63) by
    unfold repeatedSlotCost
    push_cast
    ring] at r6raw
  have r6 : 1 * (P (-7 * a / 6 + 47 / 84) - P (-13 * a / 6 + 47 / 84)) + 2 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) ≤ (4 * a / 9 + 37 / 504) := by
    linarith only [r6raw, r6m]
  have r7m : max (0 : ℝ) (-121 * a / 12 + 1) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 : P (-109 * a / 12 + 1) ≤ (0) := by
    have h := rows.site (-109 * a / 12 + 1)
    rw [show (-109 * a / 12 + 1) - a = (-121 * a / 12 + 1) by ring] at h
    exact h.trans r7m
  have r8 := rows.nonneg (-23 * a / 6 + 37 / 84)
  have r9 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r10 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) ≤ (1387 * a / 2880 + 31 / 576) := by
    linear_combination (3 / 10 : ℝ) * r0 +
      (3 / 10 : ℝ) * r1 +
      (3 / 10 : ℝ) * r2 +
      (3 / 10 : ℝ) * r3 +
      (1 / 20 : ℝ) * r4 +
      (7 / 20 : ℝ) * r5 +
      (1 / 5 : ℝ) * r6 +
      (3 / 10 : ℝ) * r7 +
      (3 / 10 : ℝ) * r8 +
      (3 / 10 : ℝ) * r9 +
      (7 / 10 : ℝ) * r10
  exact hbound.trans (by linarith only [hlo, hhi])

/-- The localized duals cover the small-donor scales through the terminal bound. -/
theorem o2_upper_local_certificate (rows : O2UpperRows P a)
    (hlo : 3179 / 30000 ≤ a) (hhi : a ≤ 2099 / 19572) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt a (637 / 6000) with h | hlo
  · exact upper_cell_1 rows hlo h
  rcases le_or_gt a (3191 / 30000) with h | hlo
  · exact upper_cell_2 rows hlo.le h
  rcases le_or_gt a (3197 / 30000) with h | hlo
  · exact upper_cell_3 rows hlo.le h
  rcases le_or_gt a (3203 / 30000) with h | hlo
  · exact upper_cell_4 rows hlo.le h
  rcases le_or_gt a (3209 / 30000) with h | hlo
  · exact upper_cell_5 rows hlo.le h
  rcases le_or_gt a (643 / 6000) with h | hlo
  · exact upper_cell_6 rows hlo.le h
  exact upper_cell_7 rows hlo.le (by linarith only [hhi])

end Erdos361.Row6
