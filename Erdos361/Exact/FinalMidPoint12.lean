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
theorem final_mid_point_12 (hP : StandingProfile U S P (1 / 12))
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hcap : WindowPairCap P (1 / 12)) : False := by
  have ha : (0 : ℝ) < 1 / 12 := by norm_num
  have hx := leastPositive_actualPeriod hP ha
  have ht := windowBound hP ha.le hcap (7 / 16) 5
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have hz := (windowMassBounds U S P _ _ hP.toIsProfile hx).1
  have hfill := profile_sub_le hP.toIsProfile (show (7 / 16 : ℝ) ≤ 37 / 84 by norm_num)
  have hfull : P (37 / 84) - P (7 / 16) = 37 / 84 - 7 / 16 := by linarith
  have htr := final_mid_triple hP hd ha (by norm_num) (by norm_num) hfull
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (3 / 56) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 14) (by norm_num)
  have r2 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 12) (by norm_num)
  have r3 := profile_monotone hP.toIsProfile (show (23 / 84 : ℝ) ≤ 31 / 112 by norm_num)
  have r4 := profile_sub_le hP.toIsProfile (show (7 / 16 : ℝ) ≤ 37 / 84 by norm_num)
  have r5 := hcap (23 / 168) (17 / 42) (by norm_num) (by norm_num) (by norm_num)
  have r6 := hcap (13 / 84) (65 / 168) (by norm_num) (by norm_num) (by norm_num)
  have r7 := hcap (31 / 168) (5 / 14) (by norm_num) (by norm_num) (by norm_num)
  have r8 := hcap (4 / 21) (59 / 168) (by norm_num) (by norm_num) (by norm_num)
  have r9 := hcap (37 / 168) (9 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r10 := hcap (5 / 21) (17 / 56) (by norm_num) (by norm_num) (by norm_num)
  have r11 := hcap (15 / 56) (23 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r12 := htr (9 / 28) (9 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r13 := htr (5 / 14) (2 / 7) (by norm_num) (by norm_num) (by norm_num)
  have r14 := htr (31 / 84) (23 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r15 := htr (37 / 84) (17 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r16 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 4) 0
    (bot := 5 / 56) (top := 31 / 336) (by norm_num) (by norm_num)
  have r17 := profile_monotone hP.toIsProfile (show (13 / 84 : ℝ) ≤ 1 / 6 by norm_num)
  have r18 := hz (show (17 / 84 : ℝ) ≤ 1 / 4 by norm_num)
  have r19 := profile_monotone hP.toIsProfile (show (5 / 21 : ℝ) ≤ 1 / 4 by norm_num)
  have r20 := profile_monotone hP.toIsProfile (show (9 / 28 : ℝ) ≤ 1 / 3 by norm_num)
  have r21 := profile_sub_le hP.toIsProfile (show (59 / 168 : ℝ) ≤ 5 / 14 by norm_num)
  have r22 := profile_monotone hP.toIsProfile (show (8 / 21 : ℝ) ≤ 65 / 168 by norm_num)
  have r23 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 12) (top := 5 / 42) (by norm_num) (by norm_num)
  have r24 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 2 / 21) (top := 17 / 168) (by norm_num) (by norm_num)
  have r25 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 2 / 21) (top := 3 / 28) (by norm_num) (by norm_num)
  have r26 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 3 / 28) (top := 5 / 42) (by norm_num) (by norm_num)
  have r27 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 6) (top := 31 / 168) (by norm_num) (by norm_num)
  have r28 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 1 / 12) (top := 5 / 56) (by norm_num) (by norm_num)
  have r29 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 1 / 12) (top := 2 / 21) (by norm_num) (by norm_num)
  have r30 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 31 / 336) (top := 17 / 168) (by norm_num) (by norm_num)
  have r31 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 31 / 336) (top := 3 / 28) (by norm_num) (by norm_num)
  have r32 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 4) 0
    (bot := 1 / 12) (top := 2 / 21) (by norm_num) (by norm_num)
  have r33 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 4) 0
    (bot := 5 / 56) (top := 17 / 168) (by norm_num) (by norm_num)
  norm_num [max_def, windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  norm_num [max_def, windowMass] at r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23
  norm_num [max_def, windowMass] at r24 r25 r26 r27 r28 r29 r30 r31 r32 r33
  linarith


end Erdos361.Reciprocal
