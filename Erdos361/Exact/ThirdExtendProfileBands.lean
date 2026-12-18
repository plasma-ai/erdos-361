module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full first band at one sixteenth -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- Reflecting eleven through fourteen copies of the first band excludes
the four gaps between successive bands. The four complete bands and the part
of the fifth through nineteen sixtieths have total width 11/240. -/
theorem third_extend_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P (1 / 16))
    (hf : P (1 / 15) - P (1 / 16) = 1 / 15 - 1 / 16)
    (hm : P (19 / 60) = 1 / 15) : False := by
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have hz := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  have gap (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 14) :
      P (1 - k * (1 / 16)) ≤ P (1 - k * (1 / 15)) := by
    have hk' : (k : ℝ) ≤ 14 := by exact_mod_cast hu
    have h := reflectRow hP.toIsProfile hP.omits hx hk 0
      (bot := 1 / 16) (top := 1 / 15) (b := 1 - k * (1 / 15)) (t := 1 - k * (1 / 16))
      (by norm_num) (by norm_num) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [hf, Nat.cast_zero, zero_mul, add_zero, add_zero, sub_self, max_self,
      show (1 : ℝ) - k * (1 / 16) - 1 + k * (1 / 16) = 0 by ring, max_self] at h
    linarith
  have h₁ := gap 14 (by decide) (by decide)
  have h₂ := gap 13 (by decide) (by decide)
  have h₃ := gap 12 (by decide) (by decide)
  have h₄ := gap 11 (by decide) (by decide)
  have hsite := @profile_sub_le _ _ _ _ hP.toIsProfile
  have hb₂ := hsite (show (2 : ℝ) / 16 ≤ 2 / 15 by norm_num)
  have hb₃ := hsite (show (3 : ℝ) / 16 ≤ 3 / 15 by norm_num)
  have hb₄ := hsite (show (4 : ℝ) / 16 ≤ 4 / 15 by norm_num)
  have hb₅ := hsite (show (5 : ℝ) / 16 ≤ 19 / 60 by norm_num)
  norm_num at h₁ h₂ h₃ h₄ hb₂ hb₃ hb₄ hb₅
  linarith

end Erdos361.Reciprocal
