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
theorem final_mid_point_15 (hP : StandingProfile U S P (1 / 15))
    (_hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hcap : WindowPairCap P (1 / 15)) : False := by
  have ha : (0 : ℝ) < 1 / 15 := by norm_num
  have ht := windowBound hP ha.le hcap (13 / 30) 6
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (11 / 420) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (17 / 420) (by norm_num)
  have r2 := hcap (13 / 140) (37 / 84) (by norm_num) (by norm_num) (by norm_num)
  have r3 := hcap (3 / 28) (179 / 420) (by norm_num) (by norm_num) (by norm_num)
  have r4 := hcap (67 / 420) (157 / 420) (by norm_num) (by norm_num) (by norm_num)
  have r5 := hcap (73 / 420) (151 / 420) (by norm_num) (by norm_num) (by norm_num)
  have r6 := hcap (19 / 84) (43 / 140) (by norm_num) (by norm_num) (by norm_num)
  have r7 := hcap (101 / 420) (41 / 140) (by norm_num) (by norm_num) (by norm_num)
  have r8 := reflectedShell_minimum hP ha 2 (t := 179 / 420) (s := 37 / 84)
    (by norm_num) (by norm_num)
  have r9 := profile_sub_le hP.toIsProfile (show (13 / 30 : ℝ) ≤ 37 / 84 by norm_num)
  norm_num [max_def, windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  linarith


end Erdos361.Reciprocal
