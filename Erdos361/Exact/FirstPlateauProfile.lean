module

public import Erdos361.Exact.FirstPlateauLarge
import Erdos361.Exact.TwoBandLeftProfile
import Erdos361.UpperBound.Rows.Row1.Assembly
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.TypedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding the two-band alternative below the first transition -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem first_plateau_mass (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hu : s ≤ 79 / 280) (hm : 1 / 20 ≤ P s) :
    P s = 1 / 20 ∧ P (79 / 280) = 1 / 20 := by
  have h := Row1.holds (79 / 280) (by norm_num) (by norm_num)
  norm_num at h
  have hc := profileLeOfThreshold U S P 420 _ _ hP.toIsProfile (by norm_num)
    ((hS.mono fun _ hn => hn.1).and hP.omits) h
  constructor <;> linarith [profile_monotone hP.toIsProfile hu]

/-- Doubling a full first band fills every interval between one
quarter and two sevenths. The mass cannot be constant there. -/
theorem first_plateau_profile (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 4 < s) (hu : s < 79 / 280) (ha : 9 / 140 < a)
    (hm : 1 / 20 ≤ P s) : P (1 / 4) - P (1 / 5) = 1 / 20 := by
  obtain ⟨hs, hb⟩ := first_plateau_mass hP hS hu.le hm
  rcases two_band_left_profile hP hS ha hb with h | ⟨_, h⟩
  · exact first_plateau_large hP hl.le (by linarith) h hs
  have hy := leastPositive_actualPeriod hP (by linarith : 0 < a)
  have hg := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 2) 0
    (bot := 1 / 8) (top := 1 / 7) (by norm_num) (by norm_num)
  norm_num at hg
  linarith [profile_sub_le hP.toIsProfile hl.le,
    profile_sub_le hP.toIsProfile (by norm_num : (79 : ℝ) / 280 ≤ 2 / 7)]

end Erdos361.Reciprocal
