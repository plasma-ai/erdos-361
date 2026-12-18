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
theorem final_mid_point_49 (hP : StandingProfile U S P (4 / 49))
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hcap : WindowPairCap P (4 / 49)) : False := by
  have ha : (0 : ℝ) < 4 / 49 := by norm_num
  have hx := leastPositive_actualPeriod hP ha
  have ht := windowBound hP ha.le hcap (11 / 28) 4
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have hz := (windowMassBounds U S P _ _ hP.toIsProfile hx).1
  have hfill := profile_sub_le hP.toIsProfile (show (11 / 28 : ℝ) ≤ 233 / 588 by norm_num)
  have hs := reflectedShell_minimum hP ha 2 (t := 233 / 588) (s := 37 / 84)
    (by norm_num) (by norm_num)
  norm_num [max_def] at hs
  have hfull : P (233 / 588) - P (11 / 28) = 233 / 588 - 11 / 28 := by linarith
  have htr := final_mid_triple hP hd ha (by norm_num) (by norm_num) hfull
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (37 / 588) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (19 / 294) (by norm_num)
  have r2 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (4 / 49) (by norm_num)
  have r3 := profile_monotone hP.toIsProfile (show (137 / 588 : ℝ) ≤ 23 / 98 by norm_num)
  have r4 := hz (show (1 / 4 : ℝ) ≤ 37 / 147 by norm_num)
  have r5 := profile_sub_le hP.toIsProfile (show (27 / 98 : ℝ) ≤ 163 / 588 by norm_num)
  have r6 := profile_monotone hP.toIsProfile (show (41 / 147 : ℝ) ≤ 55 / 196 by norm_num)
  have r7 := profile_monotone hP.toIsProfile (show (167 / 588 : ℝ) ≤ 2 / 7 by norm_num)
  have r8 := profile_monotone hP.toIsProfile (show (185 / 588 : ℝ) ≤ 31 / 98 by norm_num)
  have r9 := hz (show (65 / 196 : ℝ) ≤ 1 / 3 by norm_num)
  have r10 := profile_monotone hP.toIsProfile (show (197 / 588 : ℝ) ≤ 33 / 98 by norm_num)
  have r11 := profile_monotone hP.toIsProfile (show (211 / 588 : ℝ) ≤ 53 / 147 by norm_num)
  have r12 := profile_sub_le hP.toIsProfile (show (58 / 147 : ℝ) ≤ 233 / 588 by norm_num)
  have r13 := profile_monotone hP.toIsProfile (show (233 / 588 : ℝ) ≤ 39 / 98 by norm_num)
  have r14 := hcap (85 / 588) (233 / 588) (by norm_num) (by norm_num) (by norm_num)
  have r15 := hcap (43 / 294) (58 / 147) (by norm_num) (by norm_num) (by norm_num)
  have r16 := hcap (8 / 49) (37 / 98) (by norm_num) (by norm_num) (by norm_num)
  have r17 := hcap (5 / 28) (71 / 196) (by norm_num) (by norm_num) (by norm_num)
  have r18 := hcap (53 / 294) (53 / 147) (by norm_num) (by norm_num) (by norm_num)
  have r19 := hcap (55 / 294) (52 / 147) (by norm_num) (by norm_num) (by norm_num)
  have r20 := hcap (39 / 196) (67 / 196) (by norm_num) (by norm_num) (by norm_num)
  have r21 := hcap (17 / 84) (199 / 588) (by norm_num) (by norm_num) (by norm_num)
  have r22 := hcap (61 / 294) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have r23 := hcap (3 / 14) (16 / 49) (by norm_num) (by norm_num) (by norm_num)
  have r24 := hcap (11 / 49) (31 / 98) (by norm_num) (by norm_num) (by norm_num)
  have r25 := hcap (67 / 294) (46 / 147) (by norm_num) (by norm_num) (by norm_num)
  have r26 := hcap (34 / 147) (13 / 42) (by norm_num) (by norm_num) (by norm_num)
  have r27 := hcap (12 / 49) (29 / 98) (by norm_num) (by norm_num) (by norm_num)
  have r28 := hcap (51 / 196) (55 / 196) (by norm_num) (by norm_num) (by norm_num)
  have r29 := hcap (53 / 196) (53 / 196) (by norm_num) (by norm_num) (by norm_num)
  have r30 := htr (211 / 588) (16 / 49) (by norm_num) (by norm_num) (by norm_num)
  have r31 := htr (20 / 49) (163 / 588) (by norm_num) (by norm_num) (by norm_num)
  have r32 := htr (64 / 147) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have r33 := htr (37 / 84) (12 / 49) (by norm_num) (by norm_num) (by norm_num)
  have r34 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 1) 6
    (bot := 11 / 28) (top := 233 / 588) (b := 67 / 588) (t := 23 / 196)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r35 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 0
    (bot := 11 / 28) (top := 233 / 588) (b := 61 / 294) (t := 3 / 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r36 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 1
    (bot := 11 / 28) (top := 233 / 588) (b := 37 / 294) (t := 13 / 98)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r37 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 65 / 588) (top := 11 / 98) (by norm_num) (by norm_num)
  have r38 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 3 / 28) (top := 16 / 147) (by norm_num) (by norm_num)
  have r39 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 11 / 98) (top := 67 / 588) (by norm_num) (by norm_num)
  have r40 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 4) 0
    (bot := 53 / 588) (top := 9 / 98) (by norm_num) (by norm_num)
  have r41 := reflectedShell_minimum hP ha 2 (t := 233 / 588) (s := 37 / 84)
    (by norm_num) (by norm_num)
  have r42 := hz (show (33 / 196 : ℝ) ≤ 101 / 588 by norm_num)
  have r43 := hz (show (55 / 294 : ℝ) ≤ 19 / 98 by norm_num)
  have r44 := hz (show (37 / 196 : ℝ) ≤ 39 / 196 by norm_num)
  have r45 := hz (show (19 / 98 : ℝ) ≤ 10 / 49 by norm_num)
  have r46 := hz (show (115 / 588 : ℝ) ≤ 17 / 84 by norm_num)
  have r47 := hz (show (61 / 294 : ℝ) ≤ 32 / 147 by norm_num)
  have r48 := profile_monotone hP.toIsProfile (show (31 / 147 : ℝ) ≤ 3 / 14 by norm_num)
  have r49 := hz (show (3 / 14 : ℝ) ≤ 65 / 294 by norm_num)
  have r50 := hz (show (34 / 147 : ℝ) ≤ 12 / 49 by norm_num)
  have r51 := hz (show (1 / 4 : ℝ) ≤ 149 / 588 by norm_num)
  have r52 := hz (show (37 / 147 : ℝ) ≤ 25 / 98 by norm_num)
  have r53 := profile_monotone hP.toIsProfile (show (163 / 588 : ℝ) ≤ 55 / 196 by norm_num)
  have r54 := hz (show (163 / 588 : ℝ) ≤ 167 / 588 by norm_num)
  have r55 := hz (show (41 / 147 : ℝ) ≤ 2 / 7 by norm_num)
  have r56 := hz (show (41 / 147 : ℝ) ≤ 85 / 294 by norm_num)
  have r57 := hz (show (44 / 147 : ℝ) ≤ 13 / 42 by norm_num)
  have r58 := profile_monotone hP.toIsProfile (show (185 / 588 : ℝ) ≤ 16 / 49 by norm_num)
  have r59 := hz (show (185 / 588 : ℝ) ≤ 16 / 49 by norm_num)
  have r60 := profile_monotone hP.toIsProfile (show (185 / 588 : ℝ) ≤ 9 / 28 by norm_num)
  have r61 := hz (show (16 / 49 : ℝ) ≤ 33 / 98 by norm_num)
  have r62 := hz (show (65 / 196 : ℝ) ≤ 197 / 588 by norm_num)
  have r63 := hz (show (65 / 196 : ℝ) ≤ 199 / 588 by norm_num)
  have r64 := profile_monotone hP.toIsProfile (show (211 / 588 : ℝ) ≤ 71 / 196 by norm_num)
  have r65 := hz (show (53 / 147 : ℝ) ≤ 18 / 49 by norm_num)
  have r66 := profile_sub_le hP.toIsProfile (show (11 / 28 : ℝ) ≤ 233 / 588 by norm_num)
  have r67 := profile_sub_le hP.toIsProfile (show (64 / 147 : ℝ) ≤ 37 / 84 by norm_num)
  have r68 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 17 / 196) (by norm_num) (by norm_num)
  have r69 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 9 / 98) (by norm_num) (by norm_num)
  have r70 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 55 / 588) (by norm_num) (by norm_num)
  have r71 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 19 / 196) (by norm_num) (by norm_num)
  have r72 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 31 / 294) (by norm_num) (by norm_num)
  have r73 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 49) (top := 3 / 28) (by norm_num) (by norm_num)
  have r74 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 29 / 294) (top := 3 / 28) (by norm_num) (by norm_num)
  have r75 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 16 / 147) (top := 67 / 588) (by norm_num) (by norm_num)
  have r76 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 65 / 588) (top := 67 / 588) (by norm_num) (by norm_num)
  have r77 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 23 / 196) (top := 6 / 49) (by norm_num) (by norm_num)
  have r78 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 20 / 147) (top := 41 / 294) (by norm_num) (by norm_num)
  have r79 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 20 / 147) (top := 1 / 7) (by norm_num) (by norm_num)
  have r80 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 41 / 294) (top := 22 / 147) (by norm_num) (by norm_num)
  have r81 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 85 / 588) (top := 22 / 147) (by norm_num) (by norm_num)
  have r82 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 8 / 49) (top := 33 / 196) (by norm_num) (by norm_num)
  have r83 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 53 / 294) (top := 9 / 49) (by norm_num) (by norm_num)
  have r84 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 17 / 196) (top := 53 / 588) (by norm_num) (by norm_num)
  have r85 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 9 / 98) (top := 29 / 294) (by norm_num) (by norm_num)
  have r86 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 55 / 588) (top := 29 / 294) (by norm_num) (by norm_num)
  have r87 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 3 / 28) (top := 65 / 588) (by norm_num) (by norm_num)
  have r88 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 71 / 588) (top := 37 / 294) (by norm_num) (by norm_num)
  have r89 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 6 / 49) (top := 37 / 294) (by norm_num) (by norm_num)
  have r90 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 13 / 98) (top := 20 / 147) (by norm_num) (by norm_num)
  norm_num [max_def, windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  norm_num [max_def, windowMass] at r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23
  norm_num [max_def, windowMass] at r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35
  norm_num [max_def, windowMass] at r36 r37 r38 r39 r40 r41 r42 r43 r44 r45 r46 r47
  norm_num [max_def, windowMass] at r48 r49 r50 r51 r52 r53 r54 r55 r56 r57 r58 r59
  norm_num [max_def, windowMass] at r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 r70 r71
  norm_num [max_def, windowMass] at r72 r73 r74 r75 r76 r77 r78 r79 r80 r81 r82 r83
  norm_num [max_def, windowMass] at r84 r85 r86 r87 r88 r89 r90
  linarith


end Erdos361.Reciprocal
