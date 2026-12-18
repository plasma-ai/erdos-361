module

public import Erdos361.Exact.SevenRightData
import Erdos361.Exact.LongThirdEquality
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The bottom prefix at the order-seven tie -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- The eightfold test forces the first band to be full. Reflecting its
sevenfold and sixfold sums excludes both gaps between the three bands.
The three bands have total length only `5/72` up to the cutoff `13/36`. -/
theorem seven_right_lower_tie {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (D : SevenRightData U S P (1 / 9) (13 / 36))
    (he : P (13 / 36 - 2 / 9) = 1 / 72) : False := by
  have hP := D.hP
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have hz := profileZeroBelowScale U S P (1 / 9) hP.toIsProfile hP.scale _ le_rfl
  have hfull := long_third_eighth hP (D.hS.mono fun _ hn => hn.1)
    (s := 13 / 36) (by norm_num) (by norm_num) he
  have h₇ := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 7) 0
    (bot := 1 / 9) (top := 1 / 8) (b := 1 / 8) (t := 2 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₆ := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 6) 0
    (bot := 1 / 9) (top := 1 / 8) (b := 1 / 4) (t := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := profile_sub_le hP.toIsProfile (show (2 : ℝ) / 9 ≤ 1 / 4 by norm_num)
  have h₃ := profile_sub_le hP.toIsProfile (show (1 : ℝ) / 3 ≤ 13 / 36 by norm_num)
  norm_num at h₇ h₆
  linarith [D.hm]

end Erdos361.Reciprocal
