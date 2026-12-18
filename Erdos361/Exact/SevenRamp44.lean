module

public import Erdos361.Exact.SevenRampData
import all Erdos361.Exact.SevenEndMidEquality
import Erdos361.UpperBound.Rows.T3.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional point at nineteen forty-fourths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- In units of 1/44 the reversed windows fill (18,19]. The reflected
gap and four pairs then force (13,14] full, against the triple bound. -/
theorem seven_ramp_44 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    (hs : s = 19 / 44) (ha : a = 1 / 11) : False := by
  subst s a
  have hP := D.hP
  have hm := D.hm
  have hz := profileZeroBelowScale U S P (1 / 11) hP.toIsProfile hP.scale
  have hz₁ := hz (1 / 44) (by norm_num)
  have hz₂ := hz (2 / 44) (by norm_num)
  have hp₁ := hc (18 / 44) (6 / 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp₂ := hc (14 / 44) (10 / 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop := profile_sub_le hP.toIsProfile (show 18 / 44 ≤ 19 / 44 by norm_num)
  norm_num [windowMass] at hp₁ hp₂ hz₂ hm htop
  have hfull : P (19 / 44) - P (18 / 44) = 19 / 44 - 18 / 44 := by
    norm_num
    linarith
  have h₈ := full_reflection hP (by norm_num) (by norm_num) (by norm_num) hfull hfull
  have h₇ := profile_monotone hP.toIsProfile (show 7 / 44 ≤ 8 / 44 by norm_num)
  have hq₁ := hc (19 / 44) (5 / 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq₂ := hc (15 / 44) (9 / 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq₃ := hc (13 / 44) (11 / 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx := leastPositive_actualPeriod hP D.ha
  have hE := T3.hull_le hP hx.mem hP.scale 3 1 (by norm_num)
    (show 13 / 44 ≤ 14 / 44 by norm_num) (by norm_num)
  norm_num [windowMass] at hfull h₈ h₇ hq₁ hq₂ hq₃ hE
  linarith

end Erdos361.Reciprocal
