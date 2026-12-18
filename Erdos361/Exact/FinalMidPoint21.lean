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
theorem final_mid_point_21 (hP : StandingProfile U S P (1 / 21))
    (_hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hcap : WindowPairCap P (1 / 21)) : False := by
  have ha : (0 : ℝ) < 1 / 21 := by norm_num
  have hx := leastPositive_actualPeriod hP ha
  have ht := windowBound hP ha.le hcap (3 / 7) 8
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have hz := (windowMassBounds U S P _ _ hP.toIsProfile hx).1
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 28) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 21) (by norm_num)
  have r2 := profile_sub_le hP.toIsProfile (show (3 / 7 : ℝ) ≤ 37 / 84 by norm_num)
  have r3 := hcap (1 / 12) (37 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r4 := hcap (3 / 28) (5 / 12) (by norm_num) (by norm_num) (by norm_num)
  have r5 := hcap (11 / 84) (11 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r6 := hcap (13 / 84) (31 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r7 := hcap (5 / 28) (29 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r8 := hcap (17 / 84) (9 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r9 := hcap (19 / 84) (25 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r10 := hcap (5 / 21) (2 / 7) (by norm_num) (by norm_num) (by norm_num)
  have r11 := hcap (1 / 4) (23 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r12 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 4) 0
    (bot := 1 / 21) (top := 5 / 84) (by norm_num) (by norm_num)
  have r13 := reflectedShell_minimum hP ha 3 (t := 5 / 12) (s := 37 / 84)
    (by norm_num) (by norm_num)
  have r14 := hz (show (5 / 21 : ℝ) ≤ 2 / 7 by norm_num)
  norm_num [max_def, windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  norm_num [max_def, windowMass] at r12 r13 r14
  linarith


end Erdos361.Reciprocal
