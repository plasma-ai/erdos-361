module

public import Erdos361.Exact.ThirdExtendTransfer
import Erdos361.Exact.ThirdExtendProfileLarge
import Erdos361.Exact.ThirdExtendProfileSmall
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The interval profile from nineteen sixtieths to one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Equality at the lower endpoint forces a full terminal interval,
which rules out every minimum scale below one quarter. -/
theorem third_extend_profile {s : ℝ} (hl : 19 / 60 < s) (hu : s ≤ 1 / 3) :
    ThirdExtendProfile s := by
  intro U S P a hP hS ha hm
  have hrow := row16_holds (19 / 60) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 60 (19 / 60) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  have hwidth := Shared.profile_sub_le hP.toIsProfile hl.le
  have ht : P s - P (19 / 60) = s - 19 / 60 := by linarith
  apply Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  by_contra! hb
  rcases lt_or_ge a (2 / 15) with h | h
  · exact third_extend_small hP hS hl hu ht (by linarith) ha h
  · exact third_extend_large hP hS hl hu ht hm h hb

end Erdos361.Reciprocal
