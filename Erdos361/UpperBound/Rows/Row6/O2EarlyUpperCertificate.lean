module

public import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The early upper small-donor cover

Translations cancel the needed residual terms in the first cell. Monotonicity and the site
bound pay for the remaining terms. The five inequalities hold on the full closed cells.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1000000 in
private theorem early_upper_cell_1 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 5 / 48 ≤ a) (hhi : a ≤ 79 / 756)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hzero (z : ℝ) (h : z ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z h
  have hza := hzero a le_rfl
  have hclip (z : ℝ) (h : z ≤ a) : P z = P a := by rw [hzero z h, hza]
  have rows := o2_upper_rows hP hclass (by linarith) hexcess hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (-a + 37 / 84) (3 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a / 2 + 5 / 84) - a = (a / 2 + 5 / 84) by ring] at r0raw
  rw [show (-a + 37 / 84) + (3 * a / 2 + 5 / 84) - (1 + a) / 2 = (0) by ring] at r0raw
  have r0 : 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) + 1 * (P (3 * a / 2 + 5 / 84) - P (a / 2 + 5 / 84)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-2 * a + 37 / 84) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (5 * a / 2 + 5 / 84) - a = (3 * a / 2 + 5 / 84) by ring] at r1raw
  rw [show (-2 * a + 37 / 84) + (5 * a / 2 + 5 / 84) - (1 + a) / 2 = (0) by ring] at r1raw
  have r1 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (5 * a / 2 + 5 / 84) - P (3 * a / 2 + 5 / 84)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - a = (-a / 4 + 1 / 4) by ring,
    show (-a / 4 + 1 / 4) - a = (-5 * a / 4 + 1 / 4) by ring] at r2raw
  rw [show (3 * a / 4 + 1 / 4) + (-a / 4 + 1 / 4) - (1 + a) / 2 = (0) by ring] at r2raw
  have r2 : 1 * (P (3 * a / 4 + 1 / 4) - P (-a / 4 + 1 / 4)) + 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := rows.pair (-6 * a + 79 / 84) (13 * a / 2 - 37 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-6 * a + 79 / 84) - a = (-7 * a + 79 / 84) by ring,
    show (13 * a / 2 - 37 / 84) - a = (11 * a / 2 - 37 / 84) by ring] at r3raw
  rw [show (-6 * a + 79 / 84) + (13 * a / 2 - 37 / 84) - (1 + a) / 2 = (0) by ring] at r3raw
  have r3 : 1 * (P (-6 * a + 79 / 84) - P (-7 * a + 79 / 84)) + 1 * (P (13 * a / 2 - 37 / 84) - P (11 * a / 2 - 37 / 84)) ≤ (a / 2) := by
    linarith only [r3raw, r3m]
  have r4m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := rows.pair (2 * a + 1 / 8) (-3 * a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (2 * a + 1 / 8) - a = (a + 1 / 8) by ring,
    show (-3 * a / 2 + 3 / 8) - a = (-5 * a / 2 + 3 / 8) by ring] at r4raw
  rw [show (2 * a + 1 / 8) + (-3 * a / 2 + 3 / 8) - (1 + a) / 2 = (0) by ring] at r4raw
  have r4 : 1 * (P (2 * a + 1 / 8) - P (a + 1 / 8)) + 1 * (P (-3 * a / 2 + 3 / 8) - P (-5 * a / 2 + 3 / 8)) ≤ (a / 2) := by
    linarith only [r4raw, r4m]
  have r5m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := rows.pair (a + 1 / 8) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (a + 1 / 8) - a = (1 / 8) by ring,
    show (-a / 2 + 3 / 8) - a = (-3 * a / 2 + 3 / 8) by ring] at r5raw
  rw [show (a + 1 / 8) + (-a / 2 + 3 / 8) - (1 + a) / 2 = (0) by ring] at r5raw
  have r5 : 1 * (P (a + 1 / 8) - P (1 / 8)) + 1 * (P (-a / 2 + 3 / 8) - P (-3 * a / 2 + 3 / 8)) ≤ (a / 2) := by
    linarith only [r5raw, r5m]
  have r6m : max (0 : ℝ) (-53 * a / 2 + 58 / 21) ≤ (-9 * a / 2 + 79 / 168) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6n : max (0 : ℝ) (-29 * a / 8 + 3 / 8) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := growthRow hP.toIsProfile hx (h := 3) (by norm_num) 0 (bot := (a)) (top := (-8 * a + 79 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-5 * a / 8 + 3 / 8) (5 * a / 2 + 5 / 84)
  rw [show (((3 : ℕ) : ℝ) * (-8 * a + 79 / 84) + ((0 : ℕ) : ℝ) * a) - (5 * a / 2 + 5 / 84) = (-53 * a / 2 + 58 / 21) by push_cast; ring,
      show (-5 * a / 8 + 3 / 8) - (((3 : ℕ) : ℝ) * (a) + ((0 : ℕ) : ℝ) * a) = (-29 * a / 8 + 3 / 8) by push_cast; ring] at r6raw
  have r6 : 3 * (P (-8 * a + 79 / 84) - P (a)) - (P (5 * a / 2 + 5 / 84) - P (-5 * a / 8 + 3 / 8)) ≤ (-9 * a / 2 + 79 / 168) := by
    push_cast at r6raw
    linarith only [r6raw, r6m, r6n]
  have r7m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 4 + 1 / 4)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (-15 * a / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-3 * a + 3 / 4) + ((2 : ℕ) : ℝ) * a) - (a + 1 / 4) = (0) by push_cast; ring,
      show (-15 * a / 4 + 3 / 4) - 1 + (((1 : ℕ) : ℝ) * (7 * a / 4 + 1 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r7raw
  have r7 : 1 * (P (-3 * a + 3 / 4) - P (7 * a / 4 + 1 / 4)) + (P (-15 * a / 4 + 3 / 4) - P (a + 1 / 4)) ≤ (-19 * a / 4 + 1 / 2) := by
    push_cast at r7raw
    linarith only [r7raw, r7m, r7n]
  have r8m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 2 + 5 / 84)) (top := (7 * a / 4 + 1 / 4)) (b := (-15 * a / 4 + 3 / 4)) (t := (-11 * a / 2 + 79 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (7 * a / 4 + 1 / 4) + ((2 : ℕ) : ℝ) * a) - (-15 * a / 4 + 3 / 4) = (0) by push_cast; ring,
      show (-11 * a / 2 + 79 / 84) - 1 + (((1 : ℕ) : ℝ) * (7 * a / 2 + 5 / 84) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r8raw
  have r8 : 1 * (P (7 * a / 4 + 1 / 4) - P (7 * a / 2 + 5 / 84)) + (P (-11 * a / 2 + 79 / 84) - P (-15 * a / 4 + 3 / 4)) ≤ (-7 * a / 4 + 4 / 21) := by
    push_cast at r8raw
    linarith only [r8raw, r8m, r8n]
  have r9m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-5 * a + 79 / 84)) (top := (7 * a / 2 + 5 / 84)) (b := (-11 * a / 2 + 79 / 84)) (t := (3 * a + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (7 * a / 2 + 5 / 84) + ((2 : ℕ) : ℝ) * a) - (-11 * a / 2 + 79 / 84) = (0) by push_cast; ring,
      show (3 * a + 5 / 84) - 1 + (((1 : ℕ) : ℝ) * (-5 * a + 79 / 84) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r9raw
  have r9 : 1 * (P (7 * a / 2 + 5 / 84) - P (-5 * a + 79 / 84)) + (P (3 * a + 5 / 84) - P (-11 * a / 2 + 79 / 84)) ≤ (17 * a / 2 - 37 / 42) := by
    push_cast at r9raw
    linarith only [r9raw, r9m, r9n]
  have r10m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-13 * a / 4 + 3 / 4)) (top := (-5 * a + 79 / 84)) (b := (3 * a + 5 / 84)) (t := (5 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-5 * a + 79 / 84) + ((2 : ℕ) : ℝ) * a) - (3 * a + 5 / 84) = (0) by push_cast; ring,
      show (5 * a / 4 + 1 / 4) - 1 + (((1 : ℕ) : ℝ) * (-13 * a / 4 + 3 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r10raw
  have r10 : 1 * (P (-5 * a + 79 / 84) - P (-13 * a / 4 + 3 / 4)) + (P (5 * a / 4 + 1 / 4) - P (3 * a + 5 / 84)) ≤ (-7 * a / 4 + 4 / 21) := by
    push_cast at r10raw
    linarith only [r10raw, r10m, r10n]
  have r11m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (5 * a / 4 + 1 / 4)) (top := (-13 * a / 4 + 3 / 4)) (b := (5 * a / 4 + 1 / 4)) (t := (-13 * a / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-13 * a / 4 + 3 / 4) + ((2 : ℕ) : ℝ) * a) - (5 * a / 4 + 1 / 4) = (0) by push_cast; ring,
      show (-13 * a / 4 + 3 / 4) - 1 + (((1 : ℕ) : ℝ) * (5 * a / 4 + 1 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r11raw
  have r11 : 1 * (P (-13 * a / 4 + 3 / 4) - P (5 * a / 4 + 1 / 4)) + (P (-13 * a / 4 + 3 / 4) - P (5 * a / 4 + 1 / 4)) ≤ (-9 * a / 2 + 1 / 2) := by
    push_cast at r11raw
    linarith only [r11raw, r11m, r11n]
  have r12m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (2 * a + 1 / 8)) (top := (-3 * a / 8 + 3 / 8)) (b := (3 * a / 4 + 1 / 4)) (t := (-4 * a + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (-3 * a / 8 + 3 / 8) + ((0 : ℕ) : ℝ) * a) - (3 * a / 4 + 1 / 4) = (0) by push_cast; ring,
      show (-4 * a + 3 / 4) - 1 + (((2 : ℕ) : ℝ) * (2 * a + 1 / 8) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r12raw
  have r12 : 2 * (P (-3 * a / 8 + 3 / 8) - P (2 * a + 1 / 8)) + (P (-4 * a + 3 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (-19 * a / 4 + 1 / 2) := by
    push_cast at r12raw
    linarith only [r12raw, r12m, r12n]
  have r13m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (-a / 2 + 3 / 8)) (top := (2 * a + 1 / 8)) (b := (-4 * a + 3 / 4)) (t := (a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (2 * a + 1 / 8) + ((0 : ℕ) : ℝ) * a) - (-4 * a + 3 / 4) = (0) by push_cast; ring,
      show (a + 1 / 4) - 1 + (((2 : ℕ) : ℝ) * (-a / 2 + 3 / 8) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r13raw
  have r13 : 2 * (P (2 * a + 1 / 8) - P (-a / 2 + 3 / 8)) + (P (a + 1 / 4) - P (-4 * a + 3 / 4)) ≤ (5 * a - 1 / 2) := by
    push_cast at r13raw
    linarith only [r13raw, r13m, r13n]
  have r14m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r14n : max (0 : ℝ) (-67 * a / 8 + 7 / 8) ≤ (-63 * a / 8 + 79 / 96) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r14raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (-11 * a / 8 + 3 / 8)) (b := (7 * a / 4 + 1 / 4)) (t := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (-11 * a / 8 + 3 / 8) + ((1 : ℕ) : ℝ) * a) - (7 * a / 4 + 1 / 4) = (0) by push_cast; ring,
      show (5 * a / 8 + 3 / 8) - 1 + (((2 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((1 : ℕ) : ℝ) * a) = (-67 * a / 8 + 7 / 8) by push_cast; ring] at r14raw
  have r14 : 2 * (P (-11 * a / 8 + 3 / 8) - P (-5 * a + 3 / 4)) + (P (5 * a / 8 + 3 / 8) - P (7 * a / 4 + 1 / 4)) ≤ (-5 * a / 8 + 7 / 96) := by
    push_cast at r14raw
    linarith only [r14raw, r14m, r14n]
  have r15m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r15n : max (0 : ℝ) (-67 * a / 8 + 7 / 8) ≤ (-63 * a / 8 + 79 / 96) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r15raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (a + 1 / 8)) (b := (-3 * a + 3 / 4)) (t := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (a + 1 / 8) + ((1 : ℕ) : ℝ) * a) - (-3 * a + 3 / 4) = (0) by push_cast; ring,
      show (5 * a / 8 + 3 / 8) - 1 + (((2 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((1 : ℕ) : ℝ) * a) = (-67 * a / 8 + 7 / 8) by push_cast; ring] at r15raw
  have r15 : 2 * (P (a + 1 / 8) - P (-5 * a + 3 / 4)) + (P (5 * a / 8 + 3 / 8) - P (-3 * a + 3 / 4)) ≤ (33 * a / 8 - 41 / 96) := by
    push_cast at r15raw
    linarith only [r15raw, r15m, r15n]
  have r16m : max (0 : ℝ) (-19 * a / 8 + 1 / 4) ≤ (-19 * a / 8 + 1 / 4) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r16n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r16raw := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (a + 1 / 8)) (b := (-5 * a / 8 + 3 / 8)) (t := (3 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((3 : ℕ) : ℝ) * (a + 1 / 8) + ((0 : ℕ) : ℝ) * a) - (-5 * a / 8 + 3 / 8) = (-19 * a / 8 + 1 / 4) by push_cast; ring,
      show (3 * a / 4 + 1 / 4) - 1 + (((3 : ℕ) : ℝ) * (-a / 4 + 1 / 4) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r16raw
  have r16 : 3 * (P (a + 1 / 8) - P (-a / 4 + 1 / 4)) + (P (3 * a / 4 + 1 / 4) - P (-5 * a / 8 + 3 / 8)) ≤ (11 * a / 8 - 1 / 8) := by
    push_cast at r16raw
    linarith only [r16raw, r16m, r16n]
  have r17m : max (0 : ℝ) (21 * a - 46 / 21) ≤ (12 * a - 5 / 4) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r17n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r17raw := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (-5 * a + 3 / 4)) (b := (-6 * a + 79 / 84)) (t := (3 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((3 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((0 : ℕ) : ℝ) * a) - (-6 * a + 79 / 84) = (21 * a - 46 / 21) by push_cast; ring,
      show (3 * a / 4 + 1 / 4) - 1 + (((3 : ℕ) : ℝ) * (-a / 4 + 1 / 4) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r17raw
  have r17 : 3 * (P (-5 * a + 3 / 4) - P (-a / 4 + 1 / 4)) + (P (3 * a / 4 + 1 / 4) - P (-6 * a + 79 / 84)) ≤ (-9 * a / 4 + 1 / 4) := by
    push_cast at r17raw
    linarith only [r17raw, r17m, r17n]
  have r18m : max (0 : ℝ) (-5 * a / 8 + 1 / 8) ≤ (-5 * a / 8 + 1 / 8) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r18raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-a / 4 + 1 / 4)) (v := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (5 * a / 8 + 3 / 8) - ((1 : ℕ) : ℝ) * a = (-3 * a / 8 + 3 / 8) by push_cast; ring] at r18raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-a / 4 + 1 / 4) (5 * a / 8 + 3 / 8) (((1 : ℕ) : ℝ) * a) = (-5 * a / 8 + 1 / 8) by unfold repeatedSlotCost; push_cast; ring] at r18raw
  have r18 : 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (5 * a / 8 + 3 / 8) - P (-3 * a / 8 + 3 / 8)) ≤ (59 * a / 64 + 1 / 64) := by
    push_cast at r18raw
    linarith only [r18raw, r18m]
  have r19m : max (0 : ℝ) (-8 * a + 37 / 42) ≤ (-8 * a + 37 / 42) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r19raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-7 * a + 79 / 84)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-7 * a + 79 / 84) - ((1 : ℕ) : ℝ) * a = (-8 * a + 79 / 84) by push_cast; ring,
    show (37 / 84) - ((1 : ℕ) : ℝ) * a = (-a + 37 / 84) by push_cast; ring] at r19raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-7 * a + 79 / 84) (37 / 84) (((1 : ℕ) : ℝ) * a) = (-8 * a + 37 / 42) by unfold repeatedSlotCost; push_cast; ring] at r19raw
  have r19 : 1 * (P (-7 * a + 79 / 84) - P (-8 * a + 79 / 84)) + 2 * (P (37 / 84) - P (-a + 37 / 84)) ≤ (37 / 336) := by
    push_cast at r19raw
    linarith only [r19raw, r19m]
  have r20m : max (0 : ℝ) (-5 * a / 8 + 1 / 8) ≤ (-5 * a / 8 + 1 / 8) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r20raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-11 * a / 8 + 3 / 8)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-11 * a / 8 + 3 / 8) - ((1 : ℕ) : ℝ) * a = (-19 * a / 8 + 3 / 8) by push_cast; ring,
    show (7 * a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (3 * a / 4 + 1 / 4) by push_cast; ring] at r20raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-11 * a / 8 + 3 / 8) (7 * a / 4 + 1 / 4) (((1 : ℕ) : ℝ) * a) = (-5 * a / 8 + 1 / 8) by unfold repeatedSlotCost; push_cast; ring] at r20raw
  have r20 : 1 * (P (-11 * a / 8 + 3 / 8) - P (-19 * a / 8 + 3 / 8)) + 2 * (P (7 * a / 4 + 1 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (59 * a / 64 + 1 / 64) := by
    push_cast at r20raw
    linarith only [r20raw, r20m]
  have r21m : max (0 : ℝ) (-5 * a / 8 + 1 / 8) ≤ (-5 * a / 8 + 1 / 8) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r21raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - ((2 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (5 * a / 8 + 3 / 8) - ((2 : ℕ) : ℝ) * a = (-11 * a / 8 + 3 / 8) by push_cast; ring] at r21raw
  rw [show repeatedSlotCost (((2 : ℕ) : ℝ) * a) 1 (3 * a / 4 + 1 / 4) (5 * a / 8 + 3 / 8) (((2 : ℕ) : ℝ) * a) = (-5 * a / 8 + 1 / 8) by unfold repeatedSlotCost; push_cast; ring] at r21raw
  have r21 : 1 * (P (3 * a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (5 * a / 8 + 3 / 8) - P (-11 * a / 8 + 3 / 8)) ≤ (123 * a / 64 + 1 / 64) := by
    push_cast at r21raw
    linarith only [r21raw, r21m]
  have r22 : P (-3 * a + 37 / 84) - P a ≤ (-a / 2 + 37 / 672) := by
    rw [show (-3 * a + 37 / 84) = 37 / 84 - 3 * a by ring, hza, sub_zero]
    linarith only [hp]
  have r23m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r23n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r23raw := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-8 * a + 79 / 84)) (top := (a / 2 + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-7 * a + 79 / 84) (3 * a / 2 + 5 / 84)
  rw [show (((1 : ℕ) : ℝ) * (a / 2 + 5 / 84) + ((1 : ℕ) : ℝ) * a) - (3 * a / 2 + 5 / 84) = (0) by push_cast; ring,
      show (-7 * a + 79 / 84) - (((1 : ℕ) : ℝ) * (-8 * a + 79 / 84) + ((1 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r23raw
  have r23 : 1 * (P (a / 2 + 5 / 84) - P (-8 * a + 79 / 84)) - (P (3 * a / 2 + 5 / 84) - P (-7 * a + 79 / 84)) ≤ (0) := by
    push_cast at r23raw
    linarith only [r23raw, r23m, r23n]
  have r24m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r24n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r24raw := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-3 * a + 37 / 84)) (top := (11 * a / 2 - 37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-2 * a + 37 / 84) (13 * a / 2 - 37 / 84)
  rw [show (((1 : ℕ) : ℝ) * (11 * a / 2 - 37 / 84) + ((1 : ℕ) : ℝ) * a) - (13 * a / 2 - 37 / 84) = (0) by push_cast; ring,
      show (-2 * a + 37 / 84) - (((1 : ℕ) : ℝ) * (-3 * a + 37 / 84) + ((1 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r24raw
  have r24 : 1 * (P (11 * a / 2 - 37 / 84) - P (-3 * a + 37 / 84)) - (P (13 * a / 2 - 37 / 84) - P (-2 * a + 37 / 84)) ≤ (0) := by
    push_cast at r24raw
    linarith only [r24raw, r24m, r24n]
  have r25m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r25n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r25raw := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (a + 1 / 8)) (top := (-11 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (2 * a + 1 / 8) (-3 * a / 8 + 3 / 8)
  rw [show (((1 : ℕ) : ℝ) * (-11 * a / 8 + 3 / 8) + ((1 : ℕ) : ℝ) * a) - (-3 * a / 8 + 3 / 8) = (0) by push_cast; ring,
      show (2 * a + 1 / 8) - (((1 : ℕ) : ℝ) * (a + 1 / 8) + ((1 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r25raw
  have r25 : 1 * (P (-11 * a / 8 + 3 / 8) - P (a + 1 / 8)) - (P (-3 * a / 8 + 3 / 8) - P (2 * a + 1 / 8)) ≤ (0) := by
    push_cast at r25raw
    linarith only [r25raw, r25m, r25n]
  have r26m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r26n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r26raw := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-4 * a + 3 / 4)) (top := (2 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-3 * a + 3 / 4) (3 * a + 1 / 8)
  rw [show (((1 : ℕ) : ℝ) * (2 * a + 1 / 8) + ((1 : ℕ) : ℝ) * a) - (3 * a + 1 / 8) = (0) by push_cast; ring,
      show (-3 * a + 3 / 4) - (((1 : ℕ) : ℝ) * (-4 * a + 3 / 4) + ((1 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r26raw
  have r26 : 1 * (P (2 * a + 1 / 8) - P (-4 * a + 3 / 4)) - (P (3 * a + 1 / 8) - P (-3 * a + 3 / 4)) ≤ (0) := by
    push_cast at r26raw
    linarith only [r26raw, r26m, r26n]
  have r27 := rows.lip (5 * a / 8 + 3 / 8) (37 / 84) (by linarith only [hlo, hhi])
  have r28 := rows.monotone (3 * a + 1 / 8) (5 * a / 8 + 3 / 8) (by linarith only [hlo, hhi])
  have r29 := rows.monotone (-3 * a / 8 + 3 / 8) (-3 * a + 3 / 4) (by linarith only [hlo, hhi])
  have r30 := rows.monotone (2 * a + 1 / 8) (-3 * a / 8 + 3 / 8) (by linarith only [hlo, hhi])
  have r31 := rows.lip (-4 * a + 3 / 4) (2 * a + 1 / 8) (by linarith only [hlo, hhi])
  have r32 := rows.monotone (3 * a / 4 + 1 / 4) (-4 * a + 3 / 4) (by linarith only [hlo, hhi])
  have r33 := rows.monotone (-a / 2 + 3 / 8) (3 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r34 := rows.monotone (13 * a / 2 - 37 / 84) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi])
  have r35 := rows.monotone (-2 * a + 37 / 84) (13 * a / 2 - 37 / 84) (by linarith only [hlo, hhi])
  have r36 := rows.monotone (-11 * a / 8 + 3 / 8) (-2 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r37 := rows.monotone (-a / 4 + 1 / 4) (a + 1 / 8) (by linarith only [hlo, hhi])
  have r38 := rows.monotone (11 * a / 2 - 37 / 84) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r39 := rows.monotone (-19 * a / 8 + 3 / 8) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r40 := rows.monotone (1 / 8) (-19 * a / 8 + 3 / 8) (by linarith only [hlo, hhi])
  have r41 := rows.monotone (-5 * a / 4 + 1 / 4) (1 / 8) (by linarith only [hlo, hhi])
  have r42 := rows.monotone (-5 * a / 2 + 3 / 8) (-5 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r43 := rows.monotone (a / 2 + 5 / 84) (-5 * a / 2 + 3 / 8) (by linarith only [hlo, hhi])
  have r44 := rows.lip (a) (-8 * a + 79 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) - P a ≤ (-1099 * a / 640000000 + 1438000651 / 13440000000) := by
    linear_combination (36601 / 625000 : ℝ) * r0 +
      (13069 / 625000 : ℝ) * r1 +
      (1504549 / 10000000 : ℝ) * r2 +
      (16733 / 250000 : ℝ) * r3 +
      (1160807 / 10000000 : ℝ) * r4 +
      (1160807 / 10000000 : ℝ) * r5 +
      (13069 / 625000 : ℝ) * r6 +
      (145101 / 2500000 : ℝ) * r7 +
      (145101 / 2500000 : ℝ) * r8 +
      (145101 / 2500000 : ℝ) * r9 +
      (145101 / 2500000 : ℝ) * r10 +
      (145101 / 5000000 : ℝ) * r11 +
      (3529329 / 10000000 : ℝ) * r12 +
      (145101 / 2500000 : ℝ) * r13 +
      (52947 / 1250000 : ℝ) * r14 +
      (145101 / 2500000 : ℝ) * r15 +
      (13069 / 625000 : ℝ) * r16 +
      (16733 / 250000 : ℝ) * r17 +
      (263527 / 1000000 : ℝ) * r18 +
      (36601 / 1250000 : ℝ) * r19 +
      (52947 / 2500000 : ℝ) * r20 +
      (1569933 / 10000000 : ℝ) * r21 +
      (233267 / 250000 : ℝ) * r22 +
      (5883 / 156250 : ℝ) * r23 +
      (334659 / 5000000 : ℝ) * r24 +
      (447029 / 2500000 : ℝ) * r25 +
      (1 / 5000000 : ℝ) * r26 +
      (588399 / 625000 : ℝ) * r27 +
      (1 / 5000000 : ℝ) * r28 +
      (1 / 5000000 : ℝ) * r29 +
      (1 / 2500000 : ℝ) * r30 +
      (2948921 / 10000000 : ℝ) * r31 +
      (1 / 5000000 : ℝ) * r32 +
      (3 / 10000000 : ℝ) * r33 +
      (1 / 5000000 : ℝ) * r34 +
      (1 / 2500000 : ℝ) * r35 +
      (29281 / 1000000 : ℝ) * r36 +
      (1 / 2500000 : ℝ) * r37 +
      (1 / 5000000 : ℝ) * r38 +
      (4226129 / 5000000 : ℝ) * r39 +
      (824047 / 1000000 : ℝ) * r40 +
      (7079663 / 10000000 : ℝ) * r41 +
      (1369911 / 10000000 : ℝ) * r42 +
      (13069 / 625000 : ℝ) * r43 +
      (5251 / 1250000 : ℝ) * r44
  rw [hza, sub_zero] at hbound
  exact hexcess.not_ge (hbound.trans (by linarith only [hlo, hhi]))

private theorem early_upper_cell_2 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 79 / 756 ≤ a) (hhi : a ≤ 11 / 105)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hzero (z : ℝ) (h : z ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z h
  have hza := hzero a le_rfl
  have hclip (z : ℝ) (h : z ≤ a) : P z = P a := by rw [hzero z h, hza]
  have rows := o2_upper_rows hP hclass (by linarith) hexcess hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (2 * a + 1 / 8) (-3 * a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (2 * a + 1 / 8) - a = (a + 1 / 8) by ring,
    show (-3 * a / 2 + 3 / 8) - a = (-5 * a / 2 + 3 / 8) by ring] at r0raw
  rw [show (2 * a + 1 / 8) + (-3 * a / 2 + 3 / 8) - (1 + a) / 2 = (0) by ring] at r0raw
  have r0 : 1 * (P (2 * a + 1 / 8) - P (a + 1 / 8)) + 1 * (P (-3 * a / 2 + 3 / 8) - P (-5 * a / 2 + 3 / 8)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (a + 1 / 8) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (a + 1 / 8) - a = (1 / 8) by ring,
    show (-a / 2 + 3 / 8) - a = (-3 * a / 2 + 3 / 8) by ring] at r1raw
  rw [show (a + 1 / 8) + (-a / 2 + 3 / 8) - (1 + a) / 2 = (0) by ring] at r1raw
  have r1 : 1 * (P (a + 1 / 8) - P (1 / 8)) + 1 * (P (-a / 2 + 3 / 8) - P (-3 * a / 2 + 3 / 8)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-5 * a + 79 / 84)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (3 * a + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-3 * a + 3 / 4) + ((2 : ℕ) : ℝ) * a) - (a + 1 / 4) = (0) by push_cast; ring,
      show (3 * a + 5 / 84) - 1 + (((1 : ℕ) : ℝ) * (-5 * a + 79 / 84) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r2raw
  have r2 : 1 * (P (-3 * a + 3 / 4) - P (-5 * a + 79 / 84)) + (P (3 * a + 5 / 84) - P (a + 1 / 4)) ≤ (2 * a - 4 / 21) := by
    push_cast at r2raw
    linarith only [r2raw, r2m, r2n]
  have r3m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-7 * a / 2 + 3 / 4)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (3 * a / 2 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-3 * a + 3 / 4) + ((2 : ℕ) : ℝ) * a) - (a + 1 / 4) = (0) by push_cast; ring,
      show (3 * a / 2 + 1 / 4) - 1 + (((1 : ℕ) : ℝ) * (-7 * a / 2 + 3 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r3raw
  have r3 : 1 * (P (-3 * a + 3 / 4) - P (-7 * a / 2 + 3 / 4)) + (P (3 * a / 2 + 1 / 4) - P (a + 1 / 4)) ≤ (a / 2) := by
    push_cast at r3raw
    linarith only [r3raw, r3m, r3n]
  have r4m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (3 * a / 2 + 1 / 4)) (top := (-5 * a + 79 / 84)) (b := (3 * a + 5 / 84)) (t := (-7 * a / 2 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-5 * a + 79 / 84) + ((2 : ℕ) : ℝ) * a) - (3 * a + 5 / 84) = (0) by push_cast; ring,
      show (-7 * a / 2 + 3 / 4) - 1 + (((1 : ℕ) : ℝ) * (3 * a / 2 + 1 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r4raw
  have r4 : 1 * (P (-5 * a + 79 / 84) - P (3 * a / 2 + 1 / 4)) + (P (-7 * a / 2 + 3 / 4) - P (3 * a + 5 / 84)) ≤ (-13 * a / 2 + 29 / 42) := by
    push_cast at r4raw
    linarith only [r4raw, r4m, r4n]
  have r5m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (-a / 2 + 3 / 8)) (top := (2 * a + 1 / 8)) (b := (-4 * a + 3 / 4)) (t := (a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (2 * a + 1 / 8) + ((0 : ℕ) : ℝ) * a) - (-4 * a + 3 / 4) = (0) by push_cast; ring,
      show (a + 1 / 4) - 1 + (((2 : ℕ) : ℝ) * (-a / 2 + 3 / 8) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r5raw
  have r5 : 2 * (P (2 * a + 1 / 8) - P (-a / 2 + 3 / 8)) + (P (a + 1 / 4) - P (-4 * a + 3 / 4)) ≤ (5 * a - 1 / 2) := by
    push_cast at r5raw
    linarith only [r5raw, r5m, r5n]
  have r6m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6n : max (0 : ℝ) (-9 * a + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (a + 1 / 8)) (b := (-3 * a + 3 / 4)) (t := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (a + 1 / 8) + ((1 : ℕ) : ℝ) * a) - (-3 * a + 3 / 4) = (0) by push_cast; ring,
      show (37 / 84) - 1 + (((2 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((1 : ℕ) : ℝ) * a) = (-9 * a + 79 / 84) by push_cast; ring] at r6raw
  have r6 : 2 * (P (a + 1 / 8) - P (-5 * a + 3 / 4)) + (P (37 / 84) - P (-3 * a + 3 / 4)) ≤ (12 * a - 5 / 4) := by
    push_cast at r6raw
    linarith only [r6raw, r6m, r6n]
  have r7m : max (0 : ℝ) (-3 * a + 3 / 8) ≤ (-3 * a + 3 / 8) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-5 * a + 3 / 4)) (v := (3 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-5 * a + 3 / 4) - ((1 : ℕ) : ℝ) * a = (-6 * a + 3 / 4) by push_cast; ring,
    show (3 * a + 1 / 8) - ((1 : ℕ) : ℝ) * a = (2 * a + 1 / 8) by push_cast; ring] at r7raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-5 * a + 3 / 4) (3 * a + 1 / 8) (((1 : ℕ) : ℝ) * a) = (-3 * a + 3 / 8) by unfold repeatedSlotCost; push_cast; ring] at r7raw
  have r7 : 1 * (P (-5 * a + 3 / 4) - P (-6 * a + 3 / 4)) + 2 * (P (3 * a + 1 / 8) - P (2 * a + 1 / 8)) ≤ (5 * a / 8 + 3 / 64) := by
    push_cast at r7raw
    linarith only [r7raw, r7m]
  have r8m : max (0 : ℝ) (-3 * a + 3 / 8) ≤ (-3 * a + 3 / 8) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (-4 * a + 3 / 4)) (v := (3 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-4 * a + 3 / 4) - ((2 : ℕ) : ℝ) * a = (-6 * a + 3 / 4) by push_cast; ring,
    show (3 * a + 1 / 8) - ((2 : ℕ) : ℝ) * a = (a + 1 / 8) by push_cast; ring] at r8raw
  rw [show repeatedSlotCost (((2 : ℕ) : ℝ) * a) 1 (-4 * a + 3 / 4) (3 * a + 1 / 8) (((2 : ℕ) : ℝ) * a) = (-3 * a + 3 / 8) by unfold repeatedSlotCost; push_cast; ring] at r8raw
  have r8 : 1 * (P (-4 * a + 3 / 4) - P (-6 * a + 3 / 4)) + 2 * (P (3 * a + 1 / 8) - P (a + 1 / 8)) ≤ (13 * a / 8 + 3 / 64) := by
    push_cast at r8raw
    linarith only [r8raw, r8m]
  have r9 : P (-3 * a + 37 / 84) - P a ≤ (-a / 2 + 37 / 672) := by
    rw [show (-3 * a + 37 / 84) = 37 / 84 - 3 * a by ring, hza, sub_zero]
    linarith only [hp]
  have r10 := rows.lip (3 * a + 1 / 8) (37 / 84) (by linarith only [hlo, hhi])
  have r11 := rows.lip (-3 * a + 3 / 4) (3 * a + 1 / 8) (by linarith only [hlo, hhi])
  have r12 := rows.lip (2 * a + 1 / 8) (a + 1 / 4) (by linarith only [hlo, hhi])
  have r13 := rows.lip (-a / 2 + 3 / 8) (2 * a + 1 / 8) (by linarith only [hlo, hhi])
  have r14 := rows.lip (-5 * a + 3 / 4) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi])
  have r15 := rows.monotone (1 / 8) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r16 := rows.monotone (-6 * a + 3 / 4) (1 / 8) (by linarith only [hlo, hhi])
  have r17 := rows.monotone (-5 * a / 2 + 3 / 8) (-6 * a + 3 / 4) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) - P a ≤ (-9285697 * a / 40000000 + 176428523 / 1344000000) := by
    linear_combination (2857143 / 10000000 : ℝ) * r0 +
      (2857143 / 10000000 : ℝ) * r1 +
      (357143 / 5000000 : ℝ) * r2 +
      (357143 / 5000000 : ℝ) * r3 +
      (357143 / 5000000 : ℝ) * r4 +
      (1428571 / 10000000 : ℝ) * r5 +
      (1428571 / 10000000 : ℝ) * r6 +
      (2857143 / 10000000 : ℝ) * r7 +
      (1428571 / 10000000 : ℝ) * r8 +
      r9 +
      (8571429 / 10000000 : ℝ) * r10 +
      (1 / 10000000 : ℝ) * r11 +
      (1 / 10000000 : ℝ) * r12 +
      (1 / 5000000 : ℝ) * r13 +
      (1 / 10000000 : ℝ) * r14 +
      r15 +
      (7142857 / 10000000 : ℝ) * r16 +
      (2857143 / 10000000 : ℝ) * r17
  rw [hza, sub_zero] at hbound
  exact hexcess.not_ge (hbound.trans (by linarith only [hlo, hhi]))

private theorem early_upper_cell_3 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 11 / 105 ≤ a) (hhi : a ≤ 53 / 504)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hzero (z : ℝ) (h : z ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z h
  have hza := hzero a le_rfl
  have hclip (z : ℝ) (h : z ≤ a) : P z = P a := by rw [hzero z h, hza]
  have rows := o2_upper_rows hP hclass (by linarith) hexcess hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (-a + 37 / 84) (3 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-a + 37 / 84) - a = (-2 * a + 37 / 84) by ring,
    show (3 * a / 2 + 5 / 84) - a = (a / 2 + 5 / 84) by ring] at r0raw
  rw [show (-a + 37 / 84) + (3 * a / 2 + 5 / 84) - (1 + a) / 2 = (0) by ring] at r0raw
  have r0 : 1 * (P (-a + 37 / 84) - P (-2 * a + 37 / 84)) + 1 * (P (3 * a / 2 + 5 / 84) - P (a / 2 + 5 / 84)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := rows.pair (-2 * a + 37 / 84) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (-2 * a + 37 / 84) - a = (-3 * a + 37 / 84) by ring,
    show (5 * a / 2 + 5 / 84) - a = (3 * a / 2 + 5 / 84) by ring] at r1raw
  rw [show (-2 * a + 37 / 84) + (5 * a / 2 + 5 / 84) - (1 + a) / 2 = (0) by ring] at r1raw
  have r1 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 1 * (P (5 * a / 2 + 5 / 84) - P (3 * a / 2 + 5 / 84)) ≤ (a / 2) := by
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - a = (-a / 4 + 1 / 4) by ring,
    show (-a / 4 + 1 / 4) - a = (-5 * a / 4 + 1 / 4) by ring] at r2raw
  rw [show (3 * a / 4 + 1 / 4) + (-a / 4 + 1 / 4) - (1 + a) / 2 = (0) by ring] at r2raw
  have r2 : 1 * (P (3 * a / 4 + 1 / 4) - P (-a / 4 + 1 / 4)) + 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) ≤ (a / 2) := by
    linarith only [r2raw, r2m]
  have r3m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 4
    (bot := (-3 * a + 3 / 4)) (top := (37 / 84)) (b := (-4 * a + 47 / 84)) (t := (-a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (37 / 84) + ((4 : ℕ) : ℝ) * a) - (-4 * a + 47 / 84) = (0) by push_cast; ring,
      show (-a + 1 / 4) - 1 + (((1 : ℕ) : ℝ) * (-3 * a + 3 / 4) + ((4 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r3raw
  have r3 : 1 * (P (37 / 84) - P (-3 * a + 3 / 4)) + (P (-a + 1 / 4) - P (-4 * a + 47 / 84)) ≤ (3 * a - 13 / 42) := by
    push_cast at r3raw
    linarith only [r3raw, r3m, r3n]
  have r4m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 3
    (bot := (7 * a / 4 + 1 / 4)) (top := (-3 * a + 3 / 4)) (b := (1 / 4)) (t := (-19 * a / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-3 * a + 3 / 4) + ((3 : ℕ) : ℝ) * a) - (1 / 4) = (0) by push_cast; ring,
      show (-19 * a / 4 + 3 / 4) - 1 + (((1 : ℕ) : ℝ) * (7 * a / 4 + 1 / 4) + ((3 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r4raw
  have r4 : 1 * (P (-3 * a + 3 / 4) - P (7 * a / 4 + 1 / 4)) + (P (-19 * a / 4 + 3 / 4) - P (1 / 4)) ≤ (-19 * a / 4 + 1 / 2) := by
    push_cast at r4raw
    linarith only [r4raw, r4m, r4n]
  have r5m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 2 + 5 / 84)) (top := (7 * a / 4 + 1 / 4)) (b := (-15 * a / 4 + 3 / 4)) (t := (-11 * a / 2 + 79 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (7 * a / 4 + 1 / 4) + ((2 : ℕ) : ℝ) * a) - (-15 * a / 4 + 3 / 4) = (0) by push_cast; ring,
      show (-11 * a / 2 + 79 / 84) - 1 + (((1 : ℕ) : ℝ) * (7 * a / 2 + 5 / 84) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r5raw
  have r5 : 1 * (P (7 * a / 4 + 1 / 4) - P (7 * a / 2 + 5 / 84)) + (P (-11 * a / 2 + 79 / 84) - P (-15 * a / 4 + 3 / 4)) ≤ (-7 * a / 4 + 4 / 21) := by
    push_cast at r5raw
    linarith only [r5raw, r5m, r5n]
  have r6m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-13 * a / 4 + 3 / 4)) (top := (7 * a / 2 + 5 / 84)) (b := (-11 * a / 2 + 79 / 84)) (t := (5 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (7 * a / 2 + 5 / 84) + ((2 : ℕ) : ℝ) * a) - (-11 * a / 2 + 79 / 84) = (0) by push_cast; ring,
      show (5 * a / 4 + 1 / 4) - 1 + (((1 : ℕ) : ℝ) * (-13 * a / 4 + 3 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r6raw
  have r6 : 1 * (P (7 * a / 2 + 5 / 84) - P (-13 * a / 4 + 3 / 4)) + (P (5 * a / 4 + 1 / 4) - P (-11 * a / 2 + 79 / 84)) ≤ (27 * a / 4 - 29 / 42) := by
    push_cast at r6raw
    linarith only [r6raw, r6m, r6n]
  have r7m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (3 * a / 2 + 1 / 4)) (top := (-13 * a / 4 + 3 / 4)) (b := (5 * a / 4 + 1 / 4)) (t := (-7 * a / 2 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (-13 * a / 4 + 3 / 4) + ((2 : ℕ) : ℝ) * a) - (5 * a / 4 + 1 / 4) = (0) by push_cast; ring,
      show (-7 * a / 2 + 3 / 4) - 1 + (((1 : ℕ) : ℝ) * (3 * a / 2 + 1 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r7raw
  have r7 : 1 * (P (-13 * a / 4 + 3 / 4) - P (3 * a / 2 + 1 / 4)) + (P (-7 * a / 2 + 3 / 4) - P (5 * a / 4 + 1 / 4)) ≤ (-19 * a / 4 + 1 / 2) := by
    push_cast at r7raw
    linarith only [r7raw, r7m, r7n]
  have r8m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8raw := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-7 * a / 2 + 3 / 4)) (top := (3 * a / 2 + 1 / 4)) (b := (-7 * a / 2 + 3 / 4)) (t := (3 * a / 2 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((1 : ℕ) : ℝ) * (3 * a / 2 + 1 / 4) + ((2 : ℕ) : ℝ) * a) - (-7 * a / 2 + 3 / 4) = (0) by push_cast; ring,
      show (3 * a / 2 + 1 / 4) - 1 + (((1 : ℕ) : ℝ) * (-7 * a / 2 + 3 / 4) + ((2 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r8raw
  have r8 : 1 * (P (3 * a / 2 + 1 / 4) - P (-7 * a / 2 + 3 / 4)) + (P (3 * a / 2 + 1 / 4) - P (-7 * a / 2 + 3 / 4)) ≤ (5 * a - 1 / 2) := by
    push_cast at r8raw
    linarith only [r8raw, r8m, r8n]
  have r9m : max (0 : ℝ) (5 * a / 4 - 11 / 84) ≤ (5 * a / 4 - 11 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9n : max (0 : ℝ) (5 * a / 4 - 11 / 84) ≤ (5 * a / 4 - 11 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (5 * a / 2 + 5 / 84)) (top := (-a + 37 / 84)) (b := (3 * a / 4 + 1 / 4)) (t := (-15 * a / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (-a + 37 / 84) + ((0 : ℕ) : ℝ) * a) - (3 * a / 4 + 1 / 4) = (5 * a / 4 - 11 / 84) by push_cast; ring,
      show (-15 * a / 4 + 3 / 4) - 1 + (((2 : ℕ) : ℝ) * (5 * a / 2 + 5 / 84) + ((0 : ℕ) : ℝ) * a) = (5 * a / 4 - 11 / 84) by push_cast; ring] at r9raw
  have r9 : 2 * (P (-a + 37 / 84) - P (5 * a / 2 + 5 / 84)) + (P (-15 * a / 4 + 3 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (-9 * a / 2 + 1 / 2) := by
    push_cast at r9raw
    linarith only [r9raw, r9m, r9n]
  have r10m : max (0 : ℝ) (5 * a / 4 - 11 / 84) ≤ (5 * a / 4 - 11 / 84) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10n : max (0 : ℝ) (-9 * a + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10raw := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (-2 * a + 37 / 84)) (b := (7 * a / 4 + 1 / 4)) (t := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((2 : ℕ) : ℝ) * (-2 * a + 37 / 84) + ((1 : ℕ) : ℝ) * a) - (7 * a / 4 + 1 / 4) = (5 * a / 4 - 11 / 84) by push_cast; ring,
      show (37 / 84) - 1 + (((2 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((1 : ℕ) : ℝ) * a) = (-9 * a + 79 / 84) by push_cast; ring] at r10raw
  have r10 : 2 * (P (-2 * a + 37 / 84) - P (-5 * a + 3 / 4)) + (P (37 / 84) - P (7 * a / 4 + 1 / 4)) ≤ (29 * a / 4 - 3 / 4) := by
    push_cast at r10raw
    linarith only [r10raw, r10m, r10n]
  have r11m : max (0 : ℝ) (25 * a / 2 - 55 / 42) ≤ (25 * a / 2 - 55 / 42) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11raw := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (-5 * a + 3 / 4)) (b := (5 * a / 2 + 5 / 84)) (t := (3 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  rw [show 1 - (((3 : ℕ) : ℝ) * (-5 * a + 3 / 4) + ((0 : ℕ) : ℝ) * a) - (5 * a / 2 + 5 / 84) = (25 * a / 2 - 55 / 42) by push_cast; ring,
      show (3 * a / 4 + 1 / 4) - 1 + (((3 : ℕ) : ℝ) * (-a / 4 + 1 / 4) + ((0 : ℕ) : ℝ) * a) = (0) by push_cast; ring] at r11raw
  have r11 : 3 * (P (-5 * a + 3 / 4) - P (-a / 4 + 1 / 4)) + (P (3 * a / 4 + 1 / 4) - P (5 * a / 2 + 5 / 84)) ≤ (-7 * a / 4 + 4 / 21) := by
    push_cast at r11raw
    linarith only [r11raw, r11m, r11n]
  have r12m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-2 * a + 37 / 84)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-2 * a + 37 / 84) - ((1 : ℕ) : ℝ) * a = (-3 * a + 37 / 84) by push_cast; ring,
    show (7 * a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (3 * a / 4 + 1 / 4) by push_cast; ring] at r12raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-2 * a + 37 / 84) (7 * a / 4 + 1 / 4) (((1 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r12raw
  have r12 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 2 * (P (7 * a / 4 + 1 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (27 * a / 32 + 1 / 42) := by
    push_cast at r12raw
    linarith only [r12raw, r12m]
  have r13m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (37 / 84) - ((1 : ℕ) : ℝ) * a = (-a + 37 / 84) by push_cast; ring] at r13raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-a / 4 + 1 / 4) (37 / 84) (((1 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r13raw
  have r13 : 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (37 / 84) - P (-a + 37 / 84)) ≤ (27 * a / 32 + 1 / 42) := by
    push_cast at r13raw
    linarith only [r13raw, r13m]
  have r14m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r14raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - ((2 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (37 / 84) - ((2 : ℕ) : ℝ) * a = (-2 * a + 37 / 84) by push_cast; ring] at r14raw
  rw [show repeatedSlotCost (((2 : ℕ) : ℝ) * a) 1 (3 * a / 4 + 1 / 4) (37 / 84) (((2 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r14raw
  have r14 : 1 * (P (3 * a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (37 / 84) - P (-2 * a + 37 / 84)) ≤ (59 * a / 32 + 1 / 42) := by
    push_cast at r14raw
    linarith only [r14raw, r14m]
  have r15 : P (-3 * a + 37 / 84) - P a ≤ (-a / 2 + 37 / 672) := by
    rw [show (-3 * a + 37 / 84) = 37 / 84 - 3 * a by ring, hza, sub_zero]
    linarith only [hp]
  have r16 := rows.lip (7 * a / 4 + 1 / 4) (37 / 84) (by linarith only [hlo, hhi])
  have r17 := rows.monotone (3 * a / 4 + 1 / 4) (-a + 37 / 84) (by linarith only [hlo, hhi])
  have r18 := rows.lip (-19 * a / 4 + 3 / 4) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.monotone (1 / 4) (-19 * a / 4 + 3 / 4) (by linarith only [hlo, hhi])
  have r20 := rows.lip (-a + 1 / 4) (1 / 4) (by linarith only [hlo, hhi])
  have r21 := rows.monotone (-4 * a + 47 / 84) (-a + 1 / 4) (by linarith only [hlo, hhi])
  have r22 := rows.lip (-3 * a + 37 / 84) (-4 * a + 47 / 84) (by linarith only [hlo, hhi])
  have r23 := rows.monotone (-5 * a / 4 + 1 / 4) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r24 := rows.monotone (a / 2 + 5 / 84) (-5 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) - P a ≤ (9 * a / 20000000 + 89855977 / 840000000) := by
    linear_combination (1532741 / 10000000 : ℝ) * r0 +
      (1532741 / 10000000 : ℝ) * r1 +
      (2208221 / 10000000 : ℝ) * r2 +
      (356469 / 1000000 : ℝ) * r3 +
      (356469 / 1000000 : ℝ) * r4 +
      (34213 / 625000 : ℝ) * r5 +
      (34213 / 625000 : ℝ) * r6 +
      (34213 / 625000 : ℝ) * r7 +
      (34213 / 1250000 : ℝ) * r8 +
      (34213 / 625000 : ℝ) * r9 +
      (656889 / 10000000 : ℝ) * r10 +
      (218963 / 5000000 : ℝ) * r11 +
      (918543 / 5000000 : ℝ) * r12 +
      (656889 / 5000000 : ℝ) * r13 +
      (196929 / 1250000 : ℝ) * r14 +
      r15 +
      (1 / 10000000 : ℝ) * r16 +
      (1 / 10000000 : ℝ) * r17 +
      (1 / 10000000 : ℝ) * r18 +
      (3564689 / 10000000 : ℝ) * r19 +
      (1 / 10000000 : ℝ) * r20 +
      (3564689 / 10000000 : ℝ) * r21 +
      (1 / 10000000 : ℝ) * r22 +
      (1657543 / 2500000 : ℝ) * r23 +
      (1532741 / 10000000 : ℝ) * r24
  rw [hza, sub_zero] at hbound
  exact hexcess.not_ge (hbound.trans (by linarith only [hlo, hhi]))

private theorem early_upper_cell_4 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 53 / 504 ≤ a) (hhi : a ≤ 2 / 19)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hzero (z : ℝ) (h : z ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z h
  have hza := hzero a le_rfl
  have hclip (z : ℝ) (h : z ≤ a) : P z = P a := by rw [hzero z h, hza]
  have rows := o2_upper_rows hP hclass (by linarith) hexcess hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - a = (-a / 4 + 1 / 4) by ring,
    show (-a / 4 + 1 / 4) - a = (-5 * a / 4 + 1 / 4) by ring] at r0raw
  rw [show (3 * a / 4 + 1 / 4) + (-a / 4 + 1 / 4) - (1 + a) / 2 = (0) by ring] at r0raw
  have r0 : 1 * (P (3 * a / 4 + 1 / 4) - P (-a / 4 + 1 / 4)) + 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-2 * a + 37 / 84)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-2 * a + 37 / 84) - ((1 : ℕ) : ℝ) * a = (-3 * a + 37 / 84) by push_cast; ring,
    show (7 * a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (3 * a / 4 + 1 / 4) by push_cast; ring] at r1raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-2 * a + 37 / 84) (7 * a / 4 + 1 / 4) (((1 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r1raw
  have r1 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 2 * (P (7 * a / 4 + 1 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (27 * a / 32 + 1 / 42) := by
    push_cast at r1raw
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - ((2 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (37 / 84) - ((2 : ℕ) : ℝ) * a = (-2 * a + 37 / 84) by push_cast; ring] at r2raw
  rw [show repeatedSlotCost (((2 : ℕ) : ℝ) * a) 1 (3 * a / 4 + 1 / 4) (37 / 84) (((2 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r2raw
  have r2 : 1 * (P (3 * a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (37 / 84) - P (-2 * a + 37 / 84)) ≤ (59 * a / 32 + 1 / 42) := by
    push_cast at r2raw
    linarith only [r2raw, r2m]
  have r3 : P (-3 * a + 37 / 84) - P a ≤ (-a / 2 + 37 / 672) := by
    rw [show (-3 * a + 37 / 84) = 37 / 84 - 3 * a by ring, hza, sub_zero]
    linarith only [hp]
  have r4 := rows.lip (7 * a / 4 + 1 / 4) (37 / 84) (by linarith only [hlo, hhi])
  have r5 := rows.monotone (-2 * a + 37 / 84) (3 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r6 := rows.monotone (-5 * a / 4 + 1 / 4) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) - P a ≤ (-16562497 * a / 20000000 + 484871 / 2500000) := by
    linear_combination (1 / 2 : ℝ) * r0 +
      (3333333 / 10000000 : ℝ) * r1 +
      (1666667 / 10000000 : ℝ) * r2 +
      r3 +
      (3333333 / 5000000 : ℝ) * r4 +
      (1 / 10000000 : ℝ) * r5 +
      (6666667 / 10000000 : ℝ) * r6
  rw [hza, sub_zero] at hbound
  exact hexcess.not_ge (hbound.trans (by linarith only [hlo, hhi]))

private theorem early_upper_cell_5 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 2 / 19 ≤ a) (hhi : a ≤ 3179 / 30000)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hzero (z : ℝ) (h : z ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z h
  have hza := hzero a le_rfl
  have hclip (z : ℝ) (h : z ≤ a) : P z = P a := by rw [hzero z h, hza]
  have rows := o2_upper_rows hP hclass (by linarith) hexcess hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0raw := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - a = (-a / 4 + 1 / 4) by ring,
    show (-a / 4 + 1 / 4) - a = (-5 * a / 4 + 1 / 4) by ring] at r0raw
  rw [show (3 * a / 4 + 1 / 4) + (-a / 4 + 1 / 4) - (1 + a) / 2 = (0) by ring] at r0raw
  have r0 : 1 * (P (3 * a / 4 + 1 / 4) - P (-a / 4 + 1 / 4)) + 1 * (P (-a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) ≤ (a / 2) := by
    linarith only [r0raw, r0m]
  have r1m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-2 * a + 37 / 84)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (-2 * a + 37 / 84) - ((1 : ℕ) : ℝ) * a = (-3 * a + 37 / 84) by push_cast; ring,
    show (7 * a / 4 + 1 / 4) - ((1 : ℕ) : ℝ) * a = (3 * a / 4 + 1 / 4) by push_cast; ring] at r1raw
  rw [show repeatedSlotCost (((1 : ℕ) : ℝ) * a) 1 (-2 * a + 37 / 84) (7 * a / 4 + 1 / 4) (((1 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r1raw
  have r1 : 1 * (P (-2 * a + 37 / 84) - P (-3 * a + 37 / 84)) + 2 * (P (7 * a / 4 + 1 / 4) - P (3 * a / 4 + 1 / 4)) ≤ (27 * a / 32 + 1 / 42) := by
    push_cast at r1raw
    linarith only [r1raw, r1m]
  have r2m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2raw := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  simp only [windowMass,
    show (3 * a / 4 + 1 / 4) - ((2 : ℕ) : ℝ) * a = (-5 * a / 4 + 1 / 4) by push_cast; ring,
    show (37 / 84) - ((2 : ℕ) : ℝ) * a = (-2 * a + 37 / 84) by push_cast; ring] at r2raw
  rw [show repeatedSlotCost (((2 : ℕ) : ℝ) * a) 1 (3 * a / 4 + 1 / 4) (37 / 84) (((2 : ℕ) : ℝ) * a) = (-5 * a / 4 + 4 / 21) by unfold repeatedSlotCost; push_cast; ring] at r2raw
  have r2 : 1 * (P (3 * a / 4 + 1 / 4) - P (-5 * a / 4 + 1 / 4)) + 2 * (P (37 / 84) - P (-2 * a + 37 / 84)) ≤ (59 * a / 32 + 1 / 42) := by
    push_cast at r2raw
    linarith only [r2raw, r2m]
  have r3 : P (-3 * a + 37 / 84) - P a ≤ (-a / 2 + 37 / 672) := by
    rw [show (-3 * a + 37 / 84) = 37 / 84 - 3 * a by ring, hza, sub_zero]
    linarith only [hp]
  have r4 := rows.lip (7 * a / 4 + 1 / 4) (37 / 84) (by linarith only [hlo, hhi])
  have r5 := rows.monotone (-2 * a + 37 / 84) (3 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r6 := rows.monotone (-5 * a / 4 + 1 / 4) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have hbound : P (37 / 84) - P a ≤ (-16562497 * a / 20000000 + 484871 / 2500000) := by
    linear_combination (1 / 2 : ℝ) * r0 +
      (3333333 / 10000000 : ℝ) * r1 +
      (1666667 / 10000000 : ℝ) * r2 +
      r3 +
      (3333333 / 5000000 : ℝ) * r4 +
      (1 / 10000000 : ℝ) * r5 +
      (6666667 / 10000000 : ℝ) * r6
  rw [hza, sub_zero] at hbound
  exact hexcess.not_ge (hbound.trans (by linarith only [hlo, hhi]))

/-- Small donors are excluded from `5/48` through the start of the localized cover. -/
theorem profile_le_o2_of_small_donor_early_upper (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 5 / 48 ≤ a) (hhi : a ≤ 3179 / 30000)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt a (79 / 756) with h | hlo
  · exact early_upper_cell_1 hP hclass hlo h hp
  rcases le_or_gt a (11 / 105) with h | hlo
  · exact early_upper_cell_2 hP hclass hlo.le h hp
  rcases le_or_gt a (53 / 504) with h | hlo
  · exact early_upper_cell_3 hP hclass hlo.le h hp
  rcases le_or_gt a (2 / 19) with h | hlo
  · exact early_upper_cell_4 hP hclass hlo.le h hp
  exact early_upper_cell_5 hP hclass hlo.le hhi hp

end Erdos361.Row6
