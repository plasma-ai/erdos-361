module

public import Erdos361.Exact.EighthJoinTenthSupport
import Erdos361.Exact.EighthJoinTenthCover
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding a dense terminal interval at minimum scale one tenth -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The projection requires 24 units in the first window. The twelve
groups of incompatible intervals allow at most 23. -/
theorem eighth_join_tenth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : a = 1 / 10)
    (hd : P (23 / 60) - P (3 / 8) = 1 / 120) : False := by
  subst a
  have hcap (i w : ℕ) : eighthTenthProfile P (i + w) - eighthTenthProfile P i ≤ w := by
    have h := Shared.profile_sub_le D.hP.toIsProfile
      (show (i : ℝ) / 1440 ≤ ((i : ℝ) + w) / 1440 by linarith [Nat.cast_nonneg (α := ℝ) w])
    unfold eighthTenthProfile
    rw [Nat.cast_add]
    linarith
  have h := eighth_tenth_cover _ hcap (eighth_tenth_exclude D hd)
  norm_num [eighthTenthProfile] at h
  have hz := Shared.profileZeroBelowScale U S P _ D.hP.toIsProfile D.hP.scale _ le_rfl
  linarith only [h, hz, eighth_tenth_mass D hd]

end Erdos361.Reciprocal
