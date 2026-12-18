module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinFourDense
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reflection of the dense prefix below one eleventh -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 600000 in
/-- The two gaps force density above one half through one eleventh.
The tenth sum interval then reflects across the last occupied shell. -/
theorem eighth_join_four_bottom {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (hl : 10 / 119 ≤ a)
    (hu : a < 1 / 11) (hq : 1 / 12 - 13 * a / 15 ≤ P (23 / 60 - 3 * a))
    (h₁ : P (1 / 9) ≤ P (1 / 11)) (h₂ : P (4 / 5 - 8 * a) ≤ P (1 / 11))
    (h₃ : P (1 / 6 - a / 2) ≤ P (1 / 5 - a)) : False := by
  have hp := profile_sub_le D.hP.toIsProfile hu.le
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at hp
  have h₄ := profile_sub_le_max D.hP.toIsProfile (1 / 9) (1 / 5 - a)
  have h₅ := profile_sub_le_max D.hP.toIsProfile (4 / 5 - 8 * a) (1 / 5 - a)
  have h₆ := profile_sub_le_max D.hP.toIsProfile (1 / 6 - a / 2) (23 / 60 - 3 * a)
  have hgap : P (1 / 6 - a / 2) < P (23 / 60 - 3 * a) := by
    rcases le_max_iff.mp h₄ with h | h <;> rcases le_max_iff.mp h₅ with h' | h' <;>
      linarith only [hl, hu, hq, hp, h₁, h₂, h₃, h, h']
  have h := (le_max_iff.mp h₆).resolve_left (by linarith only [hgap])
  have hright : 23 / 60 - 3 * a ≤ 1 - 10 * a - 2 * (1 / 11 - a - P (1 / 11)) := by
    rcases le_max_iff.mp h₄ with h' | h' <;>
      linarith only [hl, hu, hq, hp, h₁, h₃, h, h']
  have hd : 1 / 11 - a < 2 * P (1 / 11) ∧
      1 - 10 * a - 10 * P (1 / 11) ≤ 1 / 6 - a / 2 := by
    rcases le_max_iff.mp h₄ with h' | h' <;> rcases le_max_iff.mp h₅ with h'' | h'' <;>
      constructor <;> linarith only [hl, hu, hq, hp, h₁, h₂, h₃, h, h', h'']
  have hdon := eighth_join_four_dense D (by linarith only [hu, hd.1]) hd.1
  exact hgap.not_ge (hdon.2 _ _ hd.2 hright)

end Erdos361.Reciprocal
