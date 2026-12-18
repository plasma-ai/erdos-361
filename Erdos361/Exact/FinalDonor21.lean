module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row6.O2StepTwoRows
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The donor of step two and parameter one at the last switch

The eighth and tenth blocks bracket the target. The four linear
combinations from Row 6 give strict bounds on the resulting cells.
The pair cap supplies the trimmed rows even at equality.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

private theorem donor21_cell_1 (rows : O2StepTwoRows P a p w)
    (hlo : 13 / 133 ≤ a) (hhi : a ≤ 101 / 1000) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) (h₁₀ : 1 ≤ 10 * a + 2 * w - 4 * p) :
    P (37 / 84) < 3 / 28 := by
  have hcost : (702296 * a / 1133827 + 318905 * p / 1133827 + 446756 * w / 1133827 +
    2963885 / 95241468) +
    (489878 / 1133827) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (318905 / 1133827) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (325044 / 1133827) * max 0 (5 * a + 2 * w - 47 / 84) < (3 / 28 : ℝ) := by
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
  have r7 := rows.translate (a) (-3 * a + 37 / 84) (-3 * a + w + 37 / 84) (Or.inl rfl) (by
    linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
    hw₂, hW, h₈, h₁₀])
  rw [show (-3 * a + 37 / 84) + (a) = (-2 * a + 37 / 84) by ring,
    show (-3 * a + w + 37 / 84) + (a) = (-2 * a + w + 37 / 84) by ring] at r7
  have r8 := rows.translate (a) (-2 * a - w + 37 / 84) (2 * a + 2 * w) (Or.inl rfl) (by linarith
    only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈,
    h₁₀])
  rw [show (-2 * a - w + 37 / 84) + (a) = (-a - w + 37 / 84) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r8
  have r9 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only
    [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈,
    h₁₀])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r9
  have r10 := rows.growthTwo
  have r11 := rows.pair (-2 * a + w + 37 / 84) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf,
    hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r11
  rw [show (-2 * a + w + 37 / 84) + (-2 * a + 37 / 84) - (1 + a) / 2 = (-9 * a / 2 + w + 8 / 21)
    by ring,
    show (-2 * a + w + 37 / 84) - a = (-3 * a + w + 37 / 84) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r11
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r11
  have r12 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW,
    h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r12
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r12
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r12
  have r13 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf,
    hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r13
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w +
    8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r13
  have r14 := rows.pair (3 * a + w) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁,
    hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r14
  rw [show (3 * a + w) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a + w) - a = (2 * a + w) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r14
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r14
  have r15 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r15
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r15
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]), add_zero] at r15
  have r16 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r16
  rw [show (2 * a + 2 * w) + (4 * a + w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by
    ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r16
  have r17 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈, h₁₀]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈, h₁₀])
  simp only [windowMass] at r17
  rw [show (3 * a + w) + (3 * a + 2 * w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by
    ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r17
  have hbound : P (37 / 84) ≤ (702296 * a / 1133827 + 318905 * p / 1133827 + 446756 * w / 1133827
    + 2963885 / 95241468) +
    (489878 / 1133827) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (318905 / 1133827) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (325044 / 1133827) * max 0 (5 * a + 2 * w - 47 / 84) := by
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
  exact hbound.trans_lt hcost

private theorem donor21_cell_2 (rows : O2StepTwoRows P a p w)
    (hlo : 101 / 1000 ≤ a) (hhi : a ≤ 51 / 500) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) :
    P (37 / 84) < 3 / 28 := by
  have hcost : (1772084 * a / 4290849 + 520666 * p / 1430283 + 2509949 * w / 8581698 +
    3237463 / 60071886) +
    (489746 / 1430283) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (220860 / 476761) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (139957 / 476761) * max 0 (5 * a + 2 * w - 47 / 84) +
    (102959 / 4290849) * max 0 (-3 * a - w + 9 / 28) < (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r1
  have r2 := rows.donor (a + w)
  rw [show (a + w) - (37 / 84 - 3 * a) = (4 * a + w - 37 / 84) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r2
  have r3 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r3
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r3
  have r4 := rows.site (3 * a + w) (-a - w + 37 / 84)
  rw [show (-a - w + 37 / 84) - (3 * a + w) = (-4 * a - 2 * w + 37 / 84) by ring] at r4
  have r5 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r5
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])] at r5
  have r6 := rows.translate (a) (2 * a + w) (2 * a + 2 * w) (Or.inl rfl) (by linarith only [hlo,
    hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  rw [show (2 * a + w) + (a) = (3 * a + w) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r6
  have r7 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only
    [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r7
  have r8 := rows.growthTwo
  have r9 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW,
    h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r9
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r9
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r9
  have r10 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf,
    hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r10
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w +
    8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r10
  have r11 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r11
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r11
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r11
  have r12 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r12
  rw [show (2 * a + 2 * w) + (4 * a + w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by
    ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r12
  have r13 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r13
  rw [show (3 * a + w) + (3 * a + 2 * w) + (37 / 84) - 1 - (a + w) = (5 * a + 2 * w - 47 / 84) by
    ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r13
  have r14 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r14
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by
    ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r14
  have hbound : P (37 / 84) ≤ (1772084 * a / 4290849 + 520666 * p / 1430283 +
    2509949 * w / 8581698 + 3237463 / 60071886) +
    (489746 / 1430283) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (220860 / 476761) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (139957 / 476761) * max 0 (5 * a + 2 * w - 47 / 84) +
    (102959 / 4290849) * max 0 (-3 * a - w + 9 / 28) := by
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
  exact hbound.trans_lt hcost

private theorem donor21_cell_3 (rows : O2StepTwoRows P a p w)
    (hlo : 51 / 500 ≤ a) (hhi : a ≤ 103 / 1000) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) :
    P (37 / 84) < 3 / 28 := by
  have hcost : (680269 * a / 2882384 + 677289 * p / 2882384 + 1635263 * w / 5764768 +
    8910599 / 121060128) +
    (105901 / 360298) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (292835 / 720596) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (452629 / 2882384) * max 0 (9 * a + 3 * w - 1) +
    (63697 / 1441192) * max 0 (-3 * a - w + 9 / 28) < (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r1
  have r2 := rows.donor (a + w)
  rw [show (a + w) - (37 / 84 - 3 * a) = (4 * a + w - 37 / 84) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r2
  have r3 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r3
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r3
  have r4 := rows.site (3 * a + w) (-a - w + 37 / 84)
  rw [show (-a - w + 37 / 84) - (3 * a + w) = (-4 * a - 2 * w + 37 / 84) by ring] at r4
  have r5 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r5
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])] at r5
  have r6 := rows.translate (a) (2 * a + w) (2 * a + 2 * w) (Or.inl rfl) (by linarith only [hlo,
    hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  rw [show (2 * a + w) + (a) = (3 * a + w) by ring,
    show (2 * a + 2 * w) + (a) = (3 * a + 2 * w) by ring] at r6
  have r7 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only
    [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r7
  have r8 := rows.growthOne
  have r9 := rows.growthTwo
  have r10 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW,
    h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r10
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r10
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r10
  have r11 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf,
    hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r11
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w +
    8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r11
  have r12 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r12
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r12
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]), add_zero] at r12
  have r13 := rows.triple (a + w) (2 * a + 2 * w) (4 * a + w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r13
  rw [show (2 * a + 2 * w) + (4 * a + w) + (4 * a + w) - 1 - (a + w) = (9 * a + 3 * w - 1) by ring,
    show (2 * a + 2 * w) - (a + w) = (a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r13
  have r14 := rows.triple (a + w) (3 * a + w) (3 * a + 2 * w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r14
  rw [show (3 * a + w) + (3 * a + 2 * w) + (4 * a + w) - 1 - (a + w) = (9 * a + 3 * w - 1) by ring,
    show (3 * a + w) - (a + w) = (2 * a) by ring,
    show (3 * a + 2 * w) - (a + w) = (2 * a + w) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r14
  have r15 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁,
      hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, hw₂, hW, h₈])
  simp only [windowMass] at r15
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by
    ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r15
  have hbound : P (37 / 84) ≤ (680269 * a / 2882384 + 677289 * p / 2882384 + 1635263 * w / 5764768
    + 8910599 / 121060128) +
    (105901 / 360298) * max 0 (-4 * a - 2 * w + 37 / 84) +
    (292835 / 720596) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (452629 / 2882384) * max 0 (9 * a + 3 * w - 1) +
    (63697 / 1441192) * max 0 (-3 * a - w + 9 / 28) := by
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
  exact hbound.trans_lt hcost

private theorem donor21_cell_4 (rows : O2StepTwoRows P a p w)
    (hlo : 103 / 1000 ≤ a) (hhi : a < 5 / 48) (hf : 3 / 28 - a ≤ p)
    (hw₁ : 2 * p ≤ w) (_hw₂ : w ≤ 4 * p) (hW : w ≤ 37 / 84 - 4 * a)
    (h₈ : 8 * a + 6 * w + 4 * p ≤ 1) :
    P (37 / 84) < 3 / 28 := by
  have hcost : (-125 * a / 204 + 4 * p / 17 - 5 * w / 102 + 481 / 2856) +
    (2 / 17) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (1 / 6) * max 0 (-3 * a - w + 9 / 28) < (3 / 28 : ℝ) := by
    simp only [max_def]
    split_ifs <;> linarith
  have r0 := rows.zero (a) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  have r1 := rows.donor (-3 * a - w + 37 / 84)
  rw [show (-3 * a - w + 37 / 84) - (37 / 84 - 3 * a) = (-w) by ring] at r1
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]), add_zero] at r1
  have r2 := rows.donor (-3 * a + 37 / 84)
  rw [show (-3 * a + 37 / 84) - (37 / 84 - 3 * a) = (0) by ring] at r2
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]), add_zero] at r2
  have r3 := rows.site (4 * a + w) (37 / 84)
  rw [show (37 / 84) - (4 * a + w) = (-4 * a - w + 37 / 84) by ring] at r3
  rw [max_eq_right (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])] at r3
  have r4 := rows.translate (a + w) (a) (-3 * a - w + 37 / 84) (Or.inr rfl) (by linarith only
    [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  rw [show (a) + (a + w) = (2 * a + w) by ring,
    show (-3 * a - w + 37 / 84) + (a + w) = (-2 * a + 37 / 84) by ring] at r4
  have r5 := rows.growthOne
  have r6 := rows.pair (3 * a) (-2 * a + 37 / 84) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW,
    h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  simp only [windowMass] at r6
  rw [show (3 * a) + (-2 * a + 37 / 84) - (1 + a) / 2 = (a / 2 - 5 / 84) by ring,
    show (3 * a) - a = (2 * a) by ring,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring] at r6
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]), add_zero] at r6
  have r7 := rows.pair (-a - w + 37 / 84) (-2 * a - w + 37 / 84) (by linarith only [hlo, hhi, hf,
    hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  simp only [windowMass] at r7
  rw [show (-a - w + 37 / 84) + (-2 * a - w + 37 / 84) - (1 + a) / 2 = (-7 * a / 2 - 2 * w +
    8 / 21) by ring,
    show (-a - w + 37 / 84) - a = (-2 * a - w + 37 / 84) by ring,
    show (-2 * a - w + 37 / 84) - a = (-3 * a - w + 37 / 84) by ring] at r7
  have r8 := rows.triple (a + w) (2 * a + w) (4 * a + w) (4 * a + w) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf,
      hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  simp only [windowMass] at r8
  rw [show (2 * a + w) + (4 * a + w) + (4 * a + w) - 1 - (a + w) = (9 * a + 2 * w - 1) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (4 * a + w) - (a + w) = (3 * a) by ring] at r8
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]), add_zero] at r8
  have r9 := rows.triple (a + w) (2 * a + w) (37 / 84) (37 / 84) (Or.inl rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf,
      hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  simp only [windowMass] at r9
  rw [show (2 * a + w) + (37 / 84) + (37 / 84) - 1 - (a + w) = (a - 5 / 42) by ring,
    show (2 * a + w) - (a + w) = (a) by ring,
    show (37 / 84) - (a + w) = (-a - w + 37 / 84) by ring] at r9
  rw [max_eq_left (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]), add_zero] at r9
  have r10 := rows.triple (2 * a) (-a - w + 37 / 84) (37 / 84) (37 / 84) (Or.inr rfl)
    (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf,
      hw₁, _hw₂, hW, h₈]) (by linarith only [hlo, hhi, hf, hw₁, _hw₂, hW, h₈])
  simp only [windowMass] at r10
  rw [show (-a - w + 37 / 84) + (37 / 84) + (37 / 84) - 1 - (2 * a) = (-3 * a - w + 9 / 28) by
    ring,
    show (-a - w + 37 / 84) - (2 * a) = (-3 * a - w + 37 / 84) by ring,
    show (37 / 84) - (2 * a) = (-2 * a + 37 / 84) by ring] at r10
  have hbound : P (37 / 84) ≤ (-125 * a / 204 + 4 * p / 17 - 5 * w / 102 + 481 / 2856) +
    (2 / 17) * max 0 (-7 * a / 2 - 2 * w + 8 / 21) +
    (1 / 6) * max 0 (-3 * a - w + 9 / 28) := by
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
  exact hbound.trans_lt hcost

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}

private theorem donor21_rows (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (D : O2Donor U S P a)
    (hd : D.d = 2) (hk : D.k = 1) (hp : 0 < P (37 / 84 - 3 * a))
    (hcap : WindowPairCap P a) : O2StepTwoRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith
  have hspan := D.span
  have hspanHi := D.span_hi
  norm_num [hd, hk] at hspan hspanHi
  have hb : a < D.b := by linarith
  have hb₁ : D.b < 1 := by linarith [D.b_le]
  have h420 := hclass.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hx := leastPositive_actualPeriod hP ha
  have hy₂ : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    simpa using Certificates.Cert8A.actualPeriod_mul hP ha (by decide : 1 ≤ 2)
  have hstep := D.smallStep hP (by rw [hd]; decide)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hlip := (windowMassBounds U S P _ a hP.toIsProfile hx).2.1
  refine ⟨fun t ht => (hzero t ht).le, ?_, profile_sub_le_max hP.toIsProfile, ?_, ?_, ?_,
    pairTrimAt ha.le hcap hlip, ?_⟩
  · intro t
    linarith only [profile_sub_le_max hP.toIsProfile (37 / 84 - 3 * a) t]
  · intro Y u v hY hu huv
    rcases hY with rfl | rfl
    · simpa only [Nat.cast_one, one_mul] using growthLimit hP.toIsProfile hx
        (h := 1) le_rfl 1 hu huv
    · rw [show a + (D.b - a) = D.b by ring]
      simpa only [Nat.cast_one, one_mul] using growthLimit hP.toIsProfile hy
        (h := 1) le_rfl 1 hu huv
  · have hg := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 ha.le D.b_ge
    simp only [Nat.cast_one, one_mul] at hg
    rw [← D.mass_eq, hzero a le_rfl, sub_zero,
      show D.b + a = 2 * a + (D.b - a) by ring, show a + a = 2 * a by ring] at hg
    linarith only [hg]
  · have hg := o2_step_two_double_growth hP D hd hp (sub_le_iff_le_add.mpr hspanHi)
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at hg
    linarith only [hg]
  · intro Y u v z hY hu hv hz
    rcases hY with rfl | rfl
    · rw [show a + (D.b - a) = D.b by ring]
      exact o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy le_rfl hu hv hz
    · exact o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy₂
        (by linarith only [ha₁, D.b_le]) hu hv hz

/-- A donor of step two and parameter one cannot reach the switch mass. -/
theorem final_donor_21 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 2) (hk : D.k = 1)
    (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (hm : 3 / 28 ≤ P (37 / 84)) : False := by
  have hd' : D.toPrefixDonor.d = 2 := hd
  have hk' : D.toPrefixDonor.k = 1 := hk
  have hclass' : ∀ᶠ n : ℕ in U, D.toPrefixDonor.d ∣ n := hclass.mono fun _ hn => by
    rw [hd']
    exact (by decide : 2 ∣ 4620).trans hn
  have h₈ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 8) (by rw [hk']; decide)
    (by rw [hd']; decide) hclass'
  have h₁₀ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 10) (by rw [hk']; decide)
    (by rw [hd']; decide) hclass'
  have hlo := D.span
  have hhi := D.span_hi
  norm_num [hd, hk] at hlo hhi
  have hleft₈ : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    linarith [D.b_le]
  have hright₁₀ : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    linarith
  have hu := le_of_not_gt fun h => h₈ ⟨hleft₈, h⟩
  have hl := le_of_not_gt fun h => h₁₀ ⟨h, hright₁₀⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hu hl
  have ha : 13 / 133 ≤ a := by linarith
  have rows := donor21_rows hP hclass ha₁ D hd hk (by linarith) hcap
  have hw := sub_le_iff_le_add.mpr hhi
  have hw' : D.b - a ≤ 37 / 84 - 4 * a := by linarith [D.b_le]
  apply hm.not_gt
  rcases le_or_gt a (101 / 1000) with h | h
  · exact donor21_cell_1 rows ha h hp hlo hw hw' hu hl
  rcases le_or_gt a (51 / 500) with h' | h'
  · exact donor21_cell_2 rows h.le h' hp hlo hw hw' hu
  rcases le_or_gt a (103 / 1000) with h'' | h''
  · exact donor21_cell_3 rows h'.le h'' hp hlo hw hw' hu
  exact donor21_cell_4 rows h''.le ha₂ hp hlo hw hw' hu

end Erdos361.Reciprocal
