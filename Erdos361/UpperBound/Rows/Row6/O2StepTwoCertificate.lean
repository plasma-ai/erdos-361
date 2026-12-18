module

public import Erdos361.UpperBound.Rows.Row6.O2StepTwoRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Middle O2 step-two certificates

The first four cells use the eighth and tenth
block bounds, and the fifth also uses the ninth block bound.
-/

@[expose] public section

namespace Erdos361.Row6

open Shared

variable {P : ℝ → ℝ} {a p w : ℝ}


theorem step_two_cell_1 (rows : O2StepTwoRows P a p w)
    (hlo : 13 / 133 ≤ a) (hhi : a ≤ 101 / 1000) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p)
    : P (37 / 84) ≤ 3 / 28 := by
  have hcost : (702296 * a / 1133827 + 318905 * p / 1133827 + 446756 * w / 1133827 + 2963885 / 95241468) + (489878 / 1133827) * max 0 (-4 * a - 2 * w + 37 / 84) + (318905 / 1133827) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (325044 / 1133827) * max 0 (5 * a + 2 * w - 47 / 84) ≤ (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r1
  have r2 := rows.donor (a + w)
  rw [show (a + w) - (37 / 84 - 3 * a) = (4 * a + w - 37 / 84) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r2
  have r3 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r3
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r3
  have r4 := rows.site (3 * a + w) (-a - w + 37 / 84)
  rw [show (-a - w + 37 / 84) - (3 * a + w) = (-4 * a - 2 * w + 37 / 84) by ring] at r4
  have r5 := rows.site (4 * a + w) (-a / 3 + w + 37 / 84)
  rw [show (-a / 3 + w + 37 / 84) - (4 * a + w) = (-13 * a / 3 + 37 / 84) by ring] at r5
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])] at r5
  have r6 := rows.site (-a / 3 + w + 37 / 84) (37 / 84)
  rw [show (37 / 84) - (-a / 3 + w + 37 / 84) = (a / 3 - w) by ring] at r6
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])] at r6
  have r7 := rows.translate (a) (-3 * a + 37 / 84) (-3 * a + w + 37 / 84) (Or.inl rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  rw [show (-3 * a + 37 / 84) + (a) = (-2 * a + 37 / 84) by ring,
    show (-3 * a + w + 37 / 84) + (a) = (-2 * a + w + 37 / 84) by ring] at r7
  have r8 := rows.translate (a) (-2 * a - w + 37 / 84) (2 * a + 2 * w) (Or.inl rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  rw [show (-2 * a - w + 37 / 84) + (a) = (-a - w + 37 / 84) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r8
  have r9 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r9
  have r10 := rows.growthTwo
  have r11 := rows.pair (-2 * a + w + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r11
  rw [show (-2 * a + w + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + w + 8 / 21) by ring,
    show (-2 * a + w + 37 / 84) - a = (-3 * a + w + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r11
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r11
  have r12 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r12
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r12
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r12
  have r13 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r13
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w + 8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r13
  have r14 := rows.pair (3 * a + w) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r14
  rw [show (3 * a + w) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r14
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r14
  have r15 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r15
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r15
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r15
  have r16 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r16
  rw [show (2 * a + 2 * w) + (4 * a + w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r16
  have r17 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r17
  rw [show (3 * a + w) + (3 * a + 2 * w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ (702296 * a / 1133827 + 318905 * p / 1133827 + 446756 * w / 1133827 + 2963885 / 95241468) + (489878 / 1133827) * max 0 (-4 * a - 2 * w + 37 / 84) + (318905 / 1133827) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (325044 / 1133827) * max 0 (5 * a + 2 * w - 47 / 84) := by
    linear_combination (489878 / 1133827 : ℝ) * r0 +
      (438305 / 1133827 : ℝ) * r1 +
      (80105 / 1133827 : ℝ) * r2 +
      (125539 / 1133827 : ℝ) * r3 +
      (489878 / 1133827 : ℝ) * r4 +
      (80105 / 1133827 : ℝ) * r5 +
      (80105 / 1133827 : ℝ) * r6 +
      (22717 / 1133827 : ℝ) * r7 +
      (244939 / 1133827 : ℝ) * r8 +
      (125539 / 1133827 : ℝ) * r9 +
      (325044 / 1133827 : ℝ) * r10 +
      (22717 / 1133827 : ℝ) * r11 +
      (80105 / 1133827 : ℝ) * r12 +
      (318905 / 1133827 : ℝ) * r13 +
      (244939 / 1133827 : ℝ) * r14 +
      (364339 / 1133827 : ℝ) * r15 +
      (80105 / 1133827 : ℝ) * r16 +
      (244939 / 1133827 : ℝ) * r17
  exact hbound.trans hcost

theorem step_two_cell_2 (rows : O2StepTwoRows P a p w)
    (hlo : 101 / 1000 ≤ a) (hhi : a ≤ 51 / 500) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p)
    : P (37 / 84) ≤ 3 / 28 := by
  have hcost : (1772084 * a / 4290849 + 520666 * p / 1430283 + 2509949 * w / 8581698 + 3237463 / 60071886) + (489746 / 1430283) * max 0 (-4 * a - 2 * w + 37 / 84) + (220860 / 476761) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (139957 / 476761) * max 0 (5 * a + 2 * w - 47 / 84) + (102959 / 4290849) * max 0 (-3 * a - w + 9 / 28) ≤ (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r1
  have r2 := rows.donor (a + w)
  rw [show (a + w) - (37 / 84 - 3 * a) = (4 * a + w - 37 / 84) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r2
  have r3 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r3
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r3
  have r4 := rows.site (3 * a + w) (-a - w + 37 / 84)
  rw [show (-a - w + 37 / 84) - (3 * a + w) = (-4 * a - 2 * w + 37 / 84) by ring] at r4
  have r5 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r5
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])] at r5
  have r6 := rows.translate (a) (2 * a + w) (2 * a + 2 * w) (Or.inl rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  rw [show (2 * a + w) + (a) = (3 * a + w) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r6
  have r7 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r7
  have r8 := rows.growthTwo
  have r9 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r9
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r9
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r9
  have r10 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r10
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w + 8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r10
  have r11 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r11
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r11
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r11
  have r12 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r12
  rw [show (2 * a + 2 * w) + (4 * a + w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r12
  have r13 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r13
  rw [show (3 * a + w) + (3 * a + 2 * w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r13
  have r14 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r14
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r14
  have hbound : P (37 / 84) ≤ (1772084 * a / 4290849 + 520666 * p / 1430283 + 2509949 * w / 8581698 + 3237463 / 60071886) + (489746 / 1430283) * max 0 (-4 * a - 2 * w + 37 / 84) + (220860 / 476761) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (139957 / 476761) * max 0 (5 * a + 2 * w - 47 / 84) + (102959 / 4290849) * max 0 (-3 * a - w + 9 / 28) := by
    linear_combination (489746 / 1430283 : ℝ) * r0 +
      (196847 / 476761 : ℝ) * r1 +
      (174998 / 1430283 : ℝ) * r2 +
      (174998 / 1430283 : ℝ) * r3 +
      (489746 / 1430283 : ℝ) * r4 +
      (174998 / 1430283 : ℝ) * r5 +
      (244873 / 1430283 : ℝ) * r6 +
      (319076 / 4290849 : ℝ) * r7 +
      (139957 / 476761 : ℝ) * r8 +
      (174998 / 1430283 : ℝ) * r9 +
      (220860 / 476761 : ℝ) * r10 +
      (1150162 / 4290849 : ℝ) * r11 +
      (174998 / 1430283 : ℝ) * r12 +
      (244873 / 1430283 : ℝ) * r13 +
      (102959 / 4290849 : ℝ) * r14
  exact hbound.trans hcost

theorem step_two_cell_3 (rows : O2StepTwoRows P a p w)
    (hlo : 51 / 500 ≤ a) (hhi : a ≤ 103 / 1000) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p)
    : P (37 / 84) ≤ 3 / 28 := by
  have hcost : (680269 * a / 2882384 + 677289 * p / 2882384 + 1635263 * w / 5764768 + 8910599 / 121060128) + (105901 / 360298) * max 0 (-4 * a - 2 * w + 37 / 84) + (292835 / 720596) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (452629 / 2882384) * max 0 (9 * a + 3 * w - 1) + (63697 / 1441192) * max 0 (-3 * a - w + 9 / 28) ≤ (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r1
  have r2 := rows.donor (a + w)
  rw [show (a + w) - (37 / 84 - 3 * a) = (4 * a + w - 37 / 84) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r2
  have r3 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r3
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r3
  have r4 := rows.site (3 * a + w) (-a - w + 37 / 84)
  rw [show (-a - w + 37 / 84) - (3 * a + w) = (-4 * a - 2 * w + 37 / 84) by ring] at r4
  have r5 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r5
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])] at r5
  have r6 := rows.translate (a) (2 * a + w) (2 * a + 2 * w) (Or.inl rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  rw [show (2 * a + w) + (a) = (3 * a + w) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r6
  have r7 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r7
  have r8 := rows.growthOne
  have r9 := rows.growthTwo
  have r10 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r10
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r10
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r10
  have r11 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r11
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w + 8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r11
  have r12 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r12
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r12
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]), add_zero] at r12
  have r13 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r13
  rw [show (2 * a + 2 * w) + (4 * a + w) + (4 * a + w) - 1 - (a + w) = (9 * a + 3 * w - 1) by ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r13
  have r14 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r14
  rw [show (3 * a + w) + (3 * a + 2 * w) + (4 * a + w) - 1 - (a + w) = (9 * a + 3 * w - 1) by ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r14
  have r15 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r15
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r15
  have hbound : P (37 / 84) ≤ (680269 * a / 2882384 + 677289 * p / 2882384 + 1635263 * w / 5764768 + 8910599 / 121060128) + (105901 / 360298) * max 0 (-4 * a - 2 * w + 37 / 84) + (292835 / 720596) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (452629 / 2882384) * max 0 (9 * a + 3 * w - 1) + (63697 / 1441192) * max 0 (-3 * a - w + 9 / 28) := by
    linear_combination (76461 / 169552 : ℝ) * r0 +
      (267967 / 720596 : ℝ) * r1 +
      (29025 / 2882384 : ℝ) * r2 +
      (240827 / 1441192 : ℝ) * r3 +
      (105901 / 360298 : ℝ) * r4 +
      (240827 / 1441192 : ℝ) * r5 +
      (105901 / 720596 : ℝ) * r6 +
      (113433 / 1441192 : ℝ) * r7 +
      (452629 / 2882384 : ℝ) * r8 +
      (452629 / 2882384 : ℝ) * r9 +
      (240827 / 1441192 : ℝ) * r10 +
      (292835 / 720596 : ℝ) * r11 +
      (1072971 / 2882384 : ℝ) * r12 +
      (29025 / 2882384 : ℝ) * r13 +
      (105901 / 720596 : ℝ) * r14 +
      (63697 / 1441192 : ℝ) * r15
  exact hbound.trans hcost

theorem step_two_cell_4 (rows : O2StepTwoRows P a p w)
    (hlo : 103 / 1000 ≤ a) (hhi : a ≤ 5 / 48) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (_hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p)
    : P (37 / 84) ≤ 3 / 28 := by
  have hcost : (-125 * a / 204 + 4 * p / 17 - 5 * w / 102 + 481 / 2856) + (2 / 17) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (1 / 6) * max 0 (-3 * a - w + 9 / 28) ≤ (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]), add_zero] at r1
  have r2 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]), add_zero] at r2
  have r3 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r3
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])] at r3
  have r4 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r4
  have r5 := rows.growthOne
  have r6 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r6
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r6
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]), add_zero] at r6
  have r7 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r7
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w + 8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r7
  have r8 := rows.triple (a + w) (2 * a + w) (4 * a + w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r8
  rw [show (2 * a + w) + (4 * a + w) + (4 * a + w) - 1 - (a + w) = (9 * a + 2 * w - 1) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r8
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]), add_zero] at r8
  have r9 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r9
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r9
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]), add_zero] at r9
  have r10 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈, _h₁₀])
  simp only [windowMass] at r10
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r10
  have hbound : P (37 / 84) ≤ (-125 * a / 204 + 4 * p / 17 - 5 * w / 102 + 481 / 2856) + (2 / 17) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) + (1 / 6) * max 0 (-3 * a - w + 9 / 28) := by
    linear_combination (13 / 34 : ℝ) * r0 +
      (4 / 17 : ℝ) * r1 +
      (13 / 34 : ℝ) * r2 +
      (13 / 34 : ℝ) * r3 +
      (5 / 102 : ℝ) * r4 +
      (13 / 34 : ℝ) * r5 +
      (13 / 34 : ℝ) * r6 +
      (2 / 17 : ℝ) * r7 +
      (13 / 68 : ℝ) * r8 +
      (29 / 204 : ℝ) * r9 +
      (1 / 6 : ℝ) * r10
  exact hbound.trans hcost

theorem step_two_cell_5 (rows : O2StepTwoRows P a p w)
    (hlo : 13 / 133 ≤ a) (hhi : a ≤ 5 / 48) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (_hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (_h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (_h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p)
    (h₉ : 9 * a + 7 * w + 4 * p ≤ 1)
    : P (37 / 84) ≤ 3 / 28 := by
  have hcost : (-311 * a / 204 + 4 * p / 17 - 23 * w / 51 + 127 / 476) ≤ (3 / 28 : ℝ) := by
    exact (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]), add_zero] at r1
  have r2 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]), add_zero] at r2
  have r3 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r3
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])] at r3
  have r4 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r4
  have r5 := rows.growthOne
  have r6 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  simp only [windowMass] at r6
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r6
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]), add_zero] at r6
  have r7 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  simp only [windowMass] at r7
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w + 8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r7
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])] at r7
  have r8 := rows.triple (a + w) (2 * a + w) (4 * a + w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  simp only [windowMass] at r8
  rw [show (2 * a + w) + (4 * a + w) + (4 * a + w) - 1 - (a + w) = (9 * a + 2 * w - 1) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r8
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]), add_zero] at r8
  have r9 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  simp only [windowMass] at r9
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r9
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]), add_zero] at r9
  have r10 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])
  simp only [windowMass] at r10
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r10
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, _h₈, _h₁₀, h₉])] at r10
  have hbound : P (37 / 84) ≤ (-311 * a / 204 + 4 * p / 17 - 23 * w / 51 + 127 / 476) := by
    linear_combination (13 / 34 : ℝ) * r0 +
      (4 / 17 : ℝ) * r1 +
      (13 / 34 : ℝ) * r2 +
      (13 / 34 : ℝ) * r3 +
      (5 / 102 : ℝ) * r4 +
      (13 / 34 : ℝ) * r5 +
      (13 / 34 : ℝ) * r6 +
      (2 / 17 : ℝ) * r7 +
      (13 / 68 : ℝ) * r8 +
      (29 / 204 : ℝ) * r9 +
      (1 / 6 : ℝ) * r10
  exact hbound.trans hcost

end Erdos361.Row6
