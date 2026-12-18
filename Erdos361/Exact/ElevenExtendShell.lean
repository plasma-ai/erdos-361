module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The reflected prefix below minimum one seventh -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- Reflecting the short prefix in the target minus four periods forces
the shell from T to R to be full. The reflection of its double in the
target minus one period leaves room for only half the shell. -/
theorem eleven_extend_shell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (_hl : 11 / 36 ≤ s) (hu : s ≤ 1 / 3) (hm : s - 1 / 4 ≤ P s)
    (ha : (1 - s) / 5 ≤ a) (hb : a < 1 / 7)
    (hpair : windowMass P a ((1 + a) / 4) ≤ a / 4) : False := by
  set T := (1 + a) / 4 with hT
  let R := 1 - 3 * a - T
  have hR : R = 1 - 3 * a - T := rfl
  have hx := leastPositive_actualPeriod hP (by linarith)
  have h₁ := reflectRow hP.toIsProfile hP.omits hx (h := 1) le_rfl 4
    (bot := a) (top := T - a) (b := R) (t := 1 - 5 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h₁
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h₁
  have hfull : R - T ≤ P R - P T := by
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
    have htail := profile_sub_le hP.toIsProfile (show 1 - 5 * a ≤ s by linarith)
    unfold windowMass at hpair
    linarith
  have h₂ := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 1
    (bot := T) (top := R) (b := T) (t := R)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h₂
  rw [max_eq_left (by linarith), max_eq_right (by linarith)] at h₂
  linarith

end Erdos361.Reciprocal
