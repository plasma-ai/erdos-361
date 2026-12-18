module

public import Erdos361.Exact.FinalDonorUpperRows
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict bounds from the Row 6 upper donor cells

Use the cutoffs of `O2EarlyUpperCertificate` with the equality pair cap.
The bounds on positive parts are affine majorants on each closed interval. -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row6 Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 7000000 in
private theorem early_upper_cell_1 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 5 / 48 ≤ a) (hhi : a ≤ 79 / 756)
    (hm : P (37 / 84) = 3 / 28) (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) :
    P (37 / 84) < 3 / 28 := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hza := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have rows := final_upper_rows hP hclass (by linarith) hm hp
  have r26n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo,
      hhi])
  have r0 := rows.pair (-a + 37 / 84) (3 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r1 := rows.pair (-2 * a + 37 / 84) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r2 := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r3 := rows.pair (-6 * a + 79 / 84) (13 * a / 2 - 37 / 84) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r4 := rows.pair (2 * a + 1 / 8) (-3 * a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r5 := rows.pair (a + 1 / 8) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only
      [hlo, hhi])
  have r6m : max (0 : ℝ) (-53 * a / 2 + 58 / 21) ≤ (-9 * a / 2 + 79 / 168) := max_le (by linarith
      only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6n : max (0 : ℝ) (-29 * a / 8 + 3 / 8) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r6 := growthRow hP.toIsProfile hx (h := 3) (by norm_num) 0 (bot := (a)) (top := (-8 * a + 79
      / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-5 * a / 8 + 3 / 8) (5 * a / 2 + 5
        / 84)
  have r7 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 4 + 1 / 4)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (-15 * a / 4 +
        3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r8 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 2 + 5 / 84)) (top := (7 * a / 4 + 1 / 4)) (b := (-15 * a / 4 + 3 / 4)) (t :=
        (-11 * a / 2 + 79 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r9 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-5 * a + 79 / 84)) (top := (7 * a / 2 + 5 / 84)) (b := (-11 * a / 2 + 79 / 84)) (t :=
        (3 * a + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r10 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-13 * a / 4 + 3 / 4)) (top := (-5 * a + 79 / 84)) (b := (3 * a + 5 / 84)) (t := (5 * a
        / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r11 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (5 * a / 4 + 1 / 4)) (top := (-13 * a / 4 + 3 / 4)) (b := (5 * a / 4 + 1 / 4)) (t :=
        (-13 * a / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r12 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (2 * a + 1 / 8)) (top := (-3 * a / 8 + 3 / 8)) (b := (3 * a / 4 + 1 / 4)) (t := (-4 * a
        + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r13 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (-a / 2 + 3 / 8)) (top := (2 * a + 1 / 8)) (b := (-4 * a + 3 / 4)) (t := (a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r15n : max (0 : ℝ) (-67 * a / 8 + 7 / 8) ≤ (-63 * a / 8 + 79 / 96) := max_le (by linarith
      only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r14 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (-11 * a / 8 + 3 / 8)) (b := (7 * a / 4 + 1 / 4)) (t := (5 *
        a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r15 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (a + 1 / 8)) (b := (-3 * a + 3 / 4)) (t := (5 * a / 8 + 3 /
        8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r16m : max (0 : ℝ) (-19 * a / 8 + 1 / 4) ≤ (-19 * a / 8 + 1 / 4) := max_le (by linarith only
      [hlo, hhi]) (by linarith only [hlo, hhi])
  have r16 := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (a + 1 / 8)) (b := (-5 * a / 8 + 3 / 8)) (t := (3 * a / 4 + 1
        / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r17m : max (0 : ℝ) (21 * a - 46 / 21) ≤ (12 * a - 5 / 4) := max_le (by linarith only [hlo,
      hhi]) (by linarith only [hlo, hhi])
  have r17 := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (-5 * a + 3 / 4)) (b := (-6 * a + 79 / 84)) (t := (3 * a / 4
        + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r21m : max (0 : ℝ) (-5 * a / 8 + 1 / 8) ≤ (-5 * a / 8 + 1 / 8) := max_le (by linarith only
      [hlo, hhi]) (by linarith only [hlo, hhi])
  have r18 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-a / 4 + 1 / 4)) (v := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r19m : max (0 : ℝ) (-8 * a + 37 / 42) ≤ (-8 * a + 37 / 42) := max_le (by linarith only [hlo,
      hhi]) (by linarith only [hlo, hhi])
  have r19 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-7 * a + 79 / 84)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r20 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-11 * a / 8 + 3 / 8)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r21 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (5 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r23 := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-8 * a + 79 / 84)) (top
      := (a / 2 + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-7 * a + 79 / 84) (3 * a / 2 + 5 /
        84)
  have r24 := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-3 * a + 37 / 84)) (top
      := (11 * a / 2 - 37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-2 * a + 37 / 84) (13 * a / 2 - 37
        / 84)
  have r25 := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (a + 1 / 8)) (top :=
      (-11 * a / 8 + 3 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (2 * a + 1 / 8) (-3 * a / 8 + 3 / 8)
  have r26 := growthRow hP.toIsProfile hx (h := 1) (by norm_num) 1 (bot := (-4 * a + 3 / 4)) (top
      := (2 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (-3 * a + 3 / 4) (3 * a + 1 / 8)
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
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at *
  ring_nf at *
  linarith only [hlo, hhi, hza, hp, r26n, r0, r1, r2, r3, r4, r5, r6m, r6n, r6, r7, r8, r9, r10,
      r11, r12, r13, r15n, r14, r15, r16m, r16, r17m, r17, r21m, r18, r19m, r19, r20, r21, r23,
      r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41,
      r42, r43, r44]

set_option maxHeartbeats 2500000 in
private theorem early_upper_cell_2 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 79 / 756 ≤ a) (hhi : a ≤ 11 / 105)
    (hm : P (37 / 84) = 3 / 28) (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) :
    P (37 / 84) < 3 / 28 := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hza := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have rows := final_upper_rows hP hclass (by linarith) hm hp
  have r6m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo,
      hhi])
  have r0 := rows.pair (2 * a + 1 / 8) (-3 * a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r1 := rows.pair (a + 1 / 8) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi]) (by linarith only
      [hlo, hhi])
  have r2 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-5 * a + 79 / 84)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (3 * a + 5 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r3 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-7 * a / 2 + 3 / 4)) (top := (-3 * a + 3 / 4)) (b := (a + 1 / 4)) (t := (3 * a / 2 + 1
        / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r4 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (3 * a / 2 + 1 / 4)) (top := (-5 * a + 79 / 84)) (b := (3 * a + 5 / 84)) (t := (-7 * a
        / 2 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r5 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (-a / 2 + 3 / 8)) (top := (2 * a + 1 / 8)) (b := (-4 * a + 3 / 4)) (t := (a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r6n : max (0 : ℝ) (-9 * a + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r6 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (a + 1 / 8)) (b := (-3 * a + 3 / 4)) (t := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r8m : max (0 : ℝ) (-3 * a + 3 / 8) ≤ (-3 * a + 3 / 8) := max_le (by linarith only [hlo,
      hhi]) (by linarith only [hlo, hhi])
  have r7 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-5 * a + 3 / 4)) (v := (3 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r8 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (-4 * a + 3 / 4)) (v := (3 * a + 1 / 8))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r10 := rows.lip (3 * a + 1 / 8) (37 / 84) (by linarith only [hlo, hhi])
  have r11 := rows.lip (-3 * a + 3 / 4) (3 * a + 1 / 8) (by linarith only [hlo, hhi])
  have r12 := rows.lip (2 * a + 1 / 8) (a + 1 / 4) (by linarith only [hlo, hhi])
  have r13 := rows.lip (-a / 2 + 3 / 8) (2 * a + 1 / 8) (by linarith only [hlo, hhi])
  have r14 := rows.lip (-5 * a + 3 / 4) (-a / 2 + 3 / 8) (by linarith only [hlo, hhi])
  have r15 := rows.monotone (1 / 8) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r16 := rows.monotone (-6 * a + 3 / 4) (1 / 8) (by linarith only [hlo, hhi])
  have r17 := rows.monotone (-5 * a / 2 + 3 / 8) (-6 * a + 3 / 4) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at *
  ring_nf at *
  linarith only [hlo, hhi, hza, hp, r6m, r0, r1, r2, r3, r4, r5, r6n, r6, r8m, r7, r8, r10, r11,
      r12, r13, r14, r15, r16, r17]

set_option maxHeartbeats 2500000 in
private theorem early_upper_cell_3 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 11 / 105 ≤ a) (hhi : a ≤ 53 / 504)
    (hm : P (37 / 84) = 3 / 28) (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) :
    P (37 / 84) < 3 / 28 := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hza := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have rows := final_upper_rows hP hclass (by linarith) hm hp
  have r11n : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo,
      hhi])
  have r0 := rows.pair (-a + 37 / 84) (3 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r1 := rows.pair (-2 * a + 37 / 84) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r2 := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r3 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 4
    (bot := (-3 * a + 3 / 4)) (top := (37 / 84)) (b := (-4 * a + 47 / 84)) (t := (-a + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r4 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 3
    (bot := (7 * a / 4 + 1 / 4)) (top := (-3 * a + 3 / 4)) (b := (1 / 4)) (t := (-19 * a / 4 + 3 /
        4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r5 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (7 * a / 2 + 5 / 84)) (top := (7 * a / 4 + 1 / 4)) (b := (-15 * a / 4 + 3 / 4)) (t :=
        (-11 * a / 2 + 79 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r6 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-13 * a / 4 + 3 / 4)) (top := (7 * a / 2 + 5 / 84)) (b := (-11 * a / 2 + 79 / 84)) (t
        := (5 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r7 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (3 * a / 2 + 1 / 4)) (top := (-13 * a / 4 + 3 / 4)) (b := (5 * a / 4 + 1 / 4)) (t :=
        (-7 * a / 2 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r8 := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 2
    (bot := (-7 * a / 2 + 3 / 4)) (top := (3 * a / 2 + 1 / 4)) (b := (-7 * a / 2 + 3 / 4)) (t := (3
        * a / 2 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r10m : max (0 : ℝ) (5 * a / 4 - 11 / 84) ≤ (5 * a / 4 - 11 / 84) := max_le (by linarith only
      [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 0
    (bot := (5 * a / 2 + 5 / 84)) (top := (-a + 37 / 84)) (b := (3 * a / 4 + 1 / 4)) (t := (-15 * a
        / 4 + 3 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r10n : max (0 : ℝ) (-9 * a + 79 / 84) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r10 := reflectRow hP.toIsProfile hP.omits hx (h := 2) (by norm_num) 1
    (bot := (-5 * a + 3 / 4)) (top := (-2 * a + 37 / 84)) (b := (7 * a / 4 + 1 / 4)) (t := (37 /
        84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r11m : max (0 : ℝ) (25 * a / 2 - 55 / 42) ≤ (25 * a / 2 - 55 / 42) := max_le (by linarith
      only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11 := reflectRow hP.toIsProfile hP.omits hx (h := 3) (by norm_num) 0
    (bot := (-a / 4 + 1 / 4)) (top := (-5 * a + 3 / 4)) (b := (5 * a / 2 + 5 / 84)) (t := (3 * a /
        4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        linarith only [hlo, hhi])
  have r14m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only
      [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-2 * a + 37 / 84)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r13 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r14 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r16 := rows.lip (7 * a / 4 + 1 / 4) (37 / 84) (by linarith only [hlo, hhi])
  have r17 := rows.monotone (3 * a / 4 + 1 / 4) (-a + 37 / 84) (by linarith only [hlo, hhi])
  have r18 := rows.lip (-19 * a / 4 + 3 / 4) (5 * a / 2 + 5 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.monotone (1 / 4) (-19 * a / 4 + 3 / 4) (by linarith only [hlo, hhi])
  have r20 := rows.lip (-a + 1 / 4) (1 / 4) (by linarith only [hlo, hhi])
  have r21 := rows.monotone (-4 * a + 47 / 84) (-a + 1 / 4) (by linarith only [hlo, hhi])
  have r22 := rows.lip (-3 * a + 37 / 84) (-4 * a + 47 / 84) (by linarith only [hlo, hhi])
  have r23 := rows.monotone (-5 * a / 4 + 1 / 4) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  have r24 := rows.monotone (a / 2 + 5 / 84) (-5 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at *
  ring_nf at *
  linarith only [hlo, hhi, hza, hp, r11n, r0, r1, r2, r3, r4, r5, r6, r7, r8, r10m, r9, r10n, r10,
      r11m, r11, r14m, r12, r13, r14, r16, r17, r18, r19, r20, r21, r22, r23, r24]

set_option maxHeartbeats 2500000 in
private theorem early_upper_cell_4 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 53 / 504 ≤ a) (hhi : a ≤ 3179 / 30000)
    (hm : P (37 / 84) = 3 / 28) (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) :
    P (37 / 84) < 3 / 28 := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hza := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have rows := final_upper_rows hP hclass (by linarith) hm hp
  have r0m : max (0 : ℝ) (0) ≤ (0) := max_le (by linarith only [hlo, hhi]) (by linarith only [hlo,
      hhi])
  have r0 := rows.pair (3 * a / 4 + 1 / 4) (-a / 4 + 1 / 4) (by linarith only [hlo, hhi]) (by
      linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-5 * a / 4 + 4 / 21) ≤ (-5 * a / 4 + 4 / 21) := max_le (by linarith only
      [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 1) (by norm_num))
    (j := 1) (by norm_num) (u := (-2 * a + 37 / 84)) (v := (7 * a / 4 + 1 / 4))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r2 := o2_repeatedSlotTriple hP h420 (Cert8A.actualPeriod_mul hP ha₀ (p := 2) (by norm_num))
    (j := 1) (by norm_num) (u := (3 * a / 4 + 1 / 4)) (v := (37 / 84))
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by
        norm_num; linarith only [hlo, hhi]) (by norm_num) (min_le_left _ _)
  have r4 := rows.lip (7 * a / 4 + 1 / 4) (37 / 84) (by linarith only [hlo, hhi])
  have r5 := rows.monotone (-2 * a + 37 / 84) (3 * a / 4 + 1 / 4) (by linarith only [hlo, hhi])
  have r6 := rows.monotone (-5 * a / 4 + 1 / 4) (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, hza, hp, r0m, r0, r2m, r1, r2, r4, r5, r6]

theorem final_upper_early (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hlo : 5 / 48 ≤ a) (hhi : a ≤ 3179 / 30000)
    (hm : P (37 / 84) = 3 / 28) (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) :
    P (37 / 84) < 3 / 28 := by
  rcases le_or_gt a (79 / 756) with h | hlo
  · exact early_upper_cell_1 hP hclass hlo h hm hp
  rcases le_or_gt a (11 / 105) with h | hlo
  · exact early_upper_cell_2 hP hclass hlo.le h hm hp
  rcases le_or_gt a (53 / 504) with h | hlo
  · exact early_upper_cell_3 hP hclass hlo.le h hm hp
  exact early_upper_cell_4 hP hclass hlo.le hhi hm hp

end Erdos361.Reciprocal
