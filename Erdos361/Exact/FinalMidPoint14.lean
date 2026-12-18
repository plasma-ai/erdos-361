module

public import Erdos361.Exact.FinalMidRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

set_option maxHeartbeats 8000000 in
theorem final_mid_point_14 (hP : StandingProfile U S P (1 / 14))
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hcap : WindowPairCap P (1 / 14)) : False := by
  have ha : (0 : ℝ) < 1 / 14 := by norm_num
  have hx := leastPositive_actualPeriod hP ha
  have ht := windowBound hP ha.le hcap (23 / 56) 5
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have hz := (windowMassBounds U S P _ _ hP.toIsProfile hx).1
  have hfill := profile_sub_le hP.toIsProfile (show (23 / 56 : ℝ) ≤ 5 / 12 by norm_num)
  have hs := reflectedShell_minimum hP ha 2 (t := 5 / 12) (s := 37 / 84)
    (by norm_num) (by norm_num)
  norm_num [max_def] at hs
  have hfull : P (5 / 12) - P (23 / 56) = 5 / 12 - 23 / 56 := by linarith
  have htr := final_mid_triple hP hd ha (by norm_num) (by norm_num) hfull
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 42) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (5 / 84) (by norm_num)
  have r2 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 14) (by norm_num)
  have r3 := profile_monotone hP.toIsProfile (show (31 / 84 : ℝ) ≤ 3 / 8 by norm_num)
  have r4 := profile_sub_le hP.toIsProfile (show (23 / 56 : ℝ) ≤ 5 / 12 by norm_num)
  have r5 := hcap (2 / 21) (37 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r6 := hcap (11 / 84) (17 / 42) (by norm_num) (by norm_num) (by norm_num)
  have r7 := hcap (1 / 7) (11 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r8 := hcap (13 / 84) (8 / 21) (by norm_num) (by norm_num) (by norm_num)
  have r9 := hcap (1 / 6) (31 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r10 := hcap (5 / 28) (5 / 14) (by norm_num) (by norm_num) (by norm_num)
  have r11 := hcap (11 / 56) (19 / 56) (by norm_num) (by norm_num) (by norm_num)
  have r12 := hcap (17 / 84) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have r13 := hcap (19 / 84) (13 / 42) (by norm_num) (by norm_num) (by norm_num)
  have r14 := hcap (5 / 21) (25 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r15 := hcap (1 / 4) (2 / 7) (by norm_num) (by norm_num) (by norm_num)
  have r16 := hcap (11 / 42) (23 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r17 := hcap (15 / 56) (15 / 56) (by norm_num) (by norm_num) (by norm_num)
  have r18 := htr (29 / 84) (13 / 42) (by norm_num) (by norm_num) (by norm_num)
  have r19 := htr (5 / 14) (25 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r20 := htr (37 / 84) (3 / 14) (by norm_num) (by norm_num) (by norm_num)
  have r21 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 1
    (bot := 23 / 56) (top := 5 / 12) (b := 2 / 21) (t := 3 / 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r22 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 3 / 28) (top := 19 / 168) (by norm_num) (by norm_num)
  have r23 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 1 / 8) (top := 11 / 84) (by norm_num) (by norm_num)
  have r24 := reflectedShell_minimum hP ha 2 (t := 5 / 12) (s := 37 / 84)
    (by norm_num) (by norm_num)
  have r25 := hz (show (17 / 84 : ℝ) ≤ 3 / 14 by norm_num)
  have r26 := hz (show (19 / 84 : ℝ) ≤ 11 / 42 by norm_num)
  have r27 := profile_monotone hP.toIsProfile (show (25 / 84 : ℝ) ≤ 13 / 42 by norm_num)
  have r28 := profile_monotone hP.toIsProfile (show (29 / 84 : ℝ) ≤ 5 / 14 by norm_num)
  have r29 := hz (show (5 / 14 : ℝ) ≤ 31 / 84 by norm_num)
  have r30 := profile_monotone hP.toIsProfile (show (31 / 84 : ℝ) ≤ 8 / 21 by norm_num)
  have r31 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 14) (top := 1 / 12) (by norm_num) (by norm_num)
  have r32 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 3 / 28) (top := 1 / 8) (by norm_num) (by norm_num)
  have r33 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 3 / 28) (top := 11 / 84) (by norm_num) (by norm_num)
  have r34 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 19 / 168) (top := 1 / 8) (by norm_num) (by norm_num)
  have r35 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 7) (top := 13 / 84) (by norm_num) (by norm_num)
  have r36 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 5 / 28) (top := 4 / 21) (by norm_num) (by norm_num)
  have r37 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 5 / 28) (top := 17 / 84) (by norm_num) (by norm_num)
  norm_num [max_def, windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  norm_num [max_def, windowMass] at r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23
  norm_num [max_def, windowMass] at r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35
  norm_num [max_def, windowMass] at r36 r37
  linarith


end Erdos361.Reciprocal
