module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallFour
import Erdos361.Exact.EighthJoinSmallHoles
import Erdos361.Exact.EighthJoinSmallLow
import Erdos361.Exact.EighthJoinSmallReduce
import Erdos361.Exact.EighthJoinSmallThree
import Erdos361.Exact.EighthJoinSmallWord
import Erdos361.Exact.EighthJoinTenth
import Erdos361.UpperBound.General.ForbiddenScales
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding minimum scales from one twenty-fourth to one ninth at 23/60 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- Three paired windows exclude scales above one tenth and force
a full terminal interval at equality. -/
private theorem eighth_join_small_tenth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 10 ≤ a) (hu : a < 1 / 9) (hc : LongThirdCap U S P) : False := by
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  rcases hl.eq_or_lt with h | h
  · have hp := pairedPrefix D.hP D.ha (hc hx) (K := 3) (T := 3 / 8)
      (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at hp
    apply eighth_join_tenth D h.symm
    linarith [D.hm, profile_sub_le D.hP.toIsProfile (by norm_num : (3 : ℝ) / 8 ≤ 23 / 60)]
  exact eighth_join_small_period D (by linarith) hc hx h hu

/-- Above one twelfth and below one eleventh, only two step-one
parameters remain for the prefix two periods below the switch. -/
theorem eighth_join_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 24 ≤ a) (hu : a < 1 / 9) (hc : LongThirdCap U S P) : False := by
  rcases lt_or_ge a (1 / 12) with h₁ | h₁
  · exact eighth_join_small_low D hl h₁ hc
  rcases lt_or_ge a (1 / 10) with h₂ | h₂
  · rcases lt_or_ge a (1 / 11) with h₃ | h₃
    · obtain ⟨j, hj, ⟨X⟩⟩ := eighth_join_small_reduce D h₁ h₂
      rcases hj with rfl | rfl
      · exact eighth_join_small_three D h₁ h₂ hc X
      · exact eighth_join_small_four D h₁ h₃ hc X
    exact eighth_join_small_eleventh D h₃ h₂ hc
  exact eighth_join_small_tenth D h₂ hu hc

end Erdos361.Reciprocal
