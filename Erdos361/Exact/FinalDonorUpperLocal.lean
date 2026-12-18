module

public import Erdos361.Exact.FinalDonorUpperRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict bounds from the Row 6 upper donor cells

Use the cutoffs of `O2UpperCertificate` with the equality pair cap.
The bounds on positive parts are affine majorants on each closed interval. -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row6

variable {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 2500000 in
private theorem upper_cell_1 (rows : O2UpperRows P a)
    (hlo : 3179 / 30000 ≤ a) (hhi : a ≤ 637 / 6000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-16 * a / 3 + 1) (-7 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r1 := rows.lip (-7 * a / 6 + 47 / 84) (37 / 84) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-10 * a + 89 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-22 * a / 3 + 1) (-13 * a / 6 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-10 * a + 89 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.pair (-19 * a / 6 + 47 / 84) (-19 * a / 3 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4m : max (0 : ℝ) (-35 * a / 6 + 13 / 21) ≤ (-1145 * a / 252 + 20839 / 43200) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.pair (-19 * a / 6 + 47 / 84) (-13 * a / 6 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r6m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r7m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r8m : max (0 : ℝ) (-65 * a / 9 + 37 / 42) ≤ (-65 * a / 9 + 37 / 42) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 := rows.repeated 2 (-a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r9m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r10 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r11 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1, r2m, r2, r3m, r3, r4m, r4, r5m, r5, r6m, r6, r7m, r7, r8m, r8,
      r9m, r9, r10, r11, r12]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_2 (rows : O2UpperRows P a)
    (hlo : 637 / 6000 ≤ a) (hhi : a ≤ 3191 / 30000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-7 * a / 6 + 47 / 84) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (-1315 * a / 504 + 839233 / 3024000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-35 * a / 6 + 13 / 21) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-19 * a / 6 + 47 / 84) (-13 * a / 6 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (-1315 * a / 504 + 839233 / 3024000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.reflect 5 (-5 * a + 47 / 84) (-59 * a / 12 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r6m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r7m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r8m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r9m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r10m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site19 := rows.site (-5 * a + 47 / 84)
  have r11 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r12 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r13 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r14 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1m, r1, r2m, r2, r3m, r3, r4, r5m, r5, r6m, r6, r7m, r7, r8m, r8,
      r9m, r9, r10m, site19, r11, r12, r13, r14]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_3 (rows : O2UpperRows P a)
    (hlo : 3191 / 30000 ≤ a) (hhi : a ≤ 3197 / 30000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.monotone (-3 * a + 47 / 84) (-11 * a / 6 + 37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (-1139 * a / 252 + 3641383 / 7560000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-22 * a / 3 + 1) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (-1139 * a / 252 + 3641383 / 7560000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.pair (-2 * a + 37 / 84) (-19 * a / 3 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.reflect 3 (-3 * a + 47 / 84) (-11 * a / 6 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.reflect 5 (-5 * a + 47 / 84) (a / 3)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.reflect 5 (-23 * a / 6 + 37 / 84) (-59 * a / 12 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 := rows.repeated 1 (-19 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r9m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r10m : max (0 : ℝ) (-25 * a / 3 + 79 / 84) ≤ (-25 * a / 3 + 79 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10 := rows.repeated 1 (-2 * a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r11m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11 := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r12m : max (0 : ℝ) (-6 * a + 47 / 63) ≤ (-6 * a + 47 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12 := rows.repeated 2 (-13 * a / 6 + 47 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r13m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r13 := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r14m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site25 := rows.site (-5 * a + 47 / 84)
  have r15m : max (0 : ℝ) (-29 * a / 6 + 37 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site27 := rows.site (-23 * a / 6 + 37 / 84)
  have r16 := rows.nonneg (a / 3)
  have r17 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r18 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r20 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r21 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1m, r1, r2m, r2, r3m, r3, r4m, r4, r5, r6, r7, r8m, r8, r9m, r9,
      r10m, r10, r11m, r11, r12m, r12, r13m, r13, r14m, site25, r15m, site27, r16, r17, r18, r19,
      r20, r21]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_4 (rows : O2UpperRows P a)
    (hlo : 3197 / 30000 ≤ a) (hhi : a ≤ 3203 / 30000) : P (37 / 84) < 3 / 28 := by
  have r0m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r0 := rows.pair (-22 * a / 3 + 1) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := rows.pair (-25 * a / 12 + 37 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-53 * a / 6 + 79 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-2 * a + 37 / 84) (-19 * a / 3 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-43 * a / 12 + 8 / 21) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.pair (-2 * a + 37 / 84) (-13 * a / 12 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.reflect 5 (-5 * a + 47 / 84) (-109 * a / 12 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.reflect 5 (-5 * a + 47 / 84) (-59 * a / 12 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.reflect 5 (-109 * a / 12 + 1) (a / 3)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.repeated 1 (25 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r8m : max (0 : ℝ) (-37 * a / 12 + 8 / 21) ≤ (-37 * a / 12 + 8 / 21) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 := rows.repeated 1 (-2 * a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r9m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r10m : max (0 : ℝ) (9 * a / 2 - 47 / 126) ≤ (9 * a / 2 - 47 / 126) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10 := rows.repeated 2 (37 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r11m : max (0 : ℝ) (-65 * a / 9 + 37 / 42) ≤ (-65 * a / 9 + 37 / 42) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11 := rows.repeated 2 (-a + 37 / 84) (-16 * a / 3 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r12m : max (0 : ℝ) (-67 * a / 18 + 32 / 63) ≤ (-67 * a / 18 + 32 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12 := rows.repeated 2 (-a + 37 / 84) (-a / 12 + 37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r13m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site24 := rows.site (-5 * a + 47 / 84)
  have r14 := rows.nonneg (-109 * a / 12 + 1)
  have r15 := rows.nonneg (-59 * a / 12 + 47 / 84)
  have r16 := rows.nonneg (a / 3)
  have r17 := rows.donor (-25 * a / 3 + 1) (by linarith only [hlo, hhi])
  have r18 := rows.donor (-37 * a / 12 + 37 / 84) (by linarith only [hlo, hhi])
  have r19 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r20 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0m, r0, r1m, r1, r2m, r2, r3m, r3, r4, r5, r6, r7m, r7, r8m, r8, r9m,
      r9, r10m, r10, r11m, r11, r12m, r12, r13m, site24, r14, r15, r16, r17, r18, r19, r20]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_5 (rows : O2UpperRows P a)
    (hlo : 3203 / 30000 ≤ a) (hhi : a ≤ 3209 / 30000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (49 * a / 12) (-21 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r1 := rows.lip (-21 * a / 4 + 1) (37 / 84) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-119 * a / 12 + 89 / 84) ≤ (-1901 * a / 504 + 6100309 / 15120000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-19 * a / 6 + 47 / 84) (-25 * a / 4 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-119 * a / 12 + 89 / 84) ≤ (-1901 * a / 504 + 6100309 / 15120000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.pair (-29 * a / 4 + 1) (-13 * a / 6 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (-14 * a / 3 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.pair (-29 * a / 4 + 1) (37 * a / 12)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.reflect 5 (-5 * a + 47 / 84) (-23 * a / 6 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.repeated 1 (25 * a / 12) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r7m : max (0 : ℝ) (-113 * a / 12 + 89 / 84) ≤ (-113 * a / 12 + 89 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.repeated 1 (-29 * a / 4 + 1) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r8m : max (0 : ℝ) (-27 * a / 2 + 3 / 2) ≤ (-27 * a / 2 + 3 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r8 := rows.repeated 1 (-29 * a / 4 + 1) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r9m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r9 := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r10m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r10 := rows.repeated 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r11m : max (0 : ℝ) (-85 * a / 6 + 205 / 126) ≤ (-85 * a / 6 + 205 / 126) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r11 := rows.repeated 2 (-25 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r12m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r12 := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r13m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site24 := rows.site (-5 * a + 47 / 84)
  have r14 := rows.nonneg (-23 * a / 6 + 37 / 84)
  have r15 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r16 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r17 := rows.donor (-33 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r18 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1, r2m, r2, r3m, r3, r4m, r4, r5, r6m, r6, r7m, r7, r8m, r8, r9m,
      r9, r10m, r10, r11m, r11, r12m, r12, r13m, site24, r14, r15, r16, r17, r18]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_6 (rows : O2UpperRows P a)
    (hlo : 3209 / 30000 ≤ a) (hhi : a ≤ 643 / 6000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (-21 * a / 4 + 1) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (14 * a / 3 - 1 / 2) ≤ (5 * a / 9 - 3209 / 54000) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := rows.pair (25 * a / 12) (37 * a / 12)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.reflect 5 (-5 * a + 47 / 84) (-109 * a / 12 + 1)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.repeated 1 (-29 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r4m : max (0 : ℝ) (13 * a / 12 - 5 / 84) ≤ (13 * a / 12 - 5 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.repeated 1 (-2 * a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r5m : max (0 : ℝ) (-33 * a / 4 + 79 / 84) ≤ (-33 * a / 4 + 79 / 84) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.repeated 1 (-2 * a + 37 / 84) (-21 * a / 4 + 1) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r6m : max (0 : ℝ) (-85 * a / 6 + 205 / 126) ≤ (-85 * a / 6 + 205 / 126) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.repeated 2 (-25 * a / 4 + 1) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r7m : max (0 : ℝ) (-17 * a / 18 + 3 / 14) ≤ (-17 * a / 18 + 3 / 14) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r7 := rows.repeated 2 (-a + 37 / 84) (49 * a / 12) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r8m : max (0 : ℝ) (-6 * a + 47 / 84) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site15 := rows.site (-5 * a + 47 / 84)
  have r9 := rows.nonneg (-109 * a / 12 + 1)
  have r10 := rows.donor (13 * a / 12) (by linarith only [hlo, hhi])
  have r11 := rows.donor (-33 * a / 4 + 1) (by linarith only [hlo, hhi])
  have r12 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1m, r1, r2, r3m, r3, r4m, r4, r5m, r5, r6m, r6, r7m, r7, r8m,
      site15, r9, r10, r11, r12]

set_option maxHeartbeats 2500000 in
private theorem upper_cell_7 (rows : O2UpperRows P a)
    (hlo : 643 / 6000 ≤ a) (hhi : a ≤ 3221 / 30000) : P (37 / 84) < 3 / 28 := by
  have r0 := rows.lip (49 * a / 12) (37 / 84) (by linarith only [hlo, hhi])
  have r1m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r1 := rows.pair (-19 * a / 6 + 47 / 84) (-a + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2m : max (0 : ℝ) (-14 * a / 3 + 1 / 2) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r2 := rows.pair (-2 * a + 37 / 84) (-13 * a / 6 + 47 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r3 := rows.reflect 5 (-109 * a / 12 + 1) (-23 * a / 6 + 37 / 84)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4m : max (0 : ℝ) (-25 * a / 6 + 1 / 2) ≤ (-25 * a / 6 + 1 / 2) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r4 := rows.repeated 1 (-2 * a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r5m : max (0 : ℝ) (-3 * a + 8 / 21) ≤ (-3 * a + 8 / 21) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r5 := rows.repeated 1 (-2 * a + 37 / 84) (37 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by norm_num)
  have r6m : max (0 : ℝ) (-40 * a / 9 + 37 / 63) ≤ (-40 * a / 9 + 37 / 63) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have r6 := rows.repeated 2 (-a + 37 / 84) (-7 * a / 6 + 47 / 84) (by norm_num)
    (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
    (by norm_num; linarith only [hlo, hhi]) (by intro _; linarith only [hlo, hhi])
  have r7m : max (0 : ℝ) (-121 * a / 12 + 1) ≤ (0) :=
    max_le (by linarith only [hlo, hhi]) (by linarith only [hlo, hhi])
  have site13 := rows.site (-109 * a / 12 + 1)
  have r8 := rows.nonneg (-23 * a / 6 + 37 / 84)
  have r9 := rows.donor (-25 * a / 6 + 47 / 84) (by linarith only [hlo, hhi])
  have r10 := rows.donor (-3 * a + 37 / 84) (by linarith only [hlo, hhi])
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at *
  ring_nf at *
  linarith only [hlo, hhi, r0, r1m, r1, r2m, r2, r3, r4m, r4, r5m, r5, r6m, r6, r7m, site13, r8,
      r9, r10]

theorem final_upper_local (rows : O2UpperRows P a)
    (hlo : 3179 / 30000 ≤ a) (hhi : a ≤ 2099 / 19572) : P (37 / 84) < 3 / 28 := by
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

end Erdos361.Reciprocal
