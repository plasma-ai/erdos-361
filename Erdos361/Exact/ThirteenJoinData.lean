module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Positive minimum scales at eleven thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

structure ThirteenJoinData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  hm : P (11 / 36) = 1 / 18
  ha : 0 < a
  hb : a ≤ 327 / 5000

namespace ThirteenJoinData

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem hD (D : ThirteenJoinData U S P a) : ∀ᶠ n in U, 4620 ∣ n :=
  D.hS.mono fun _ hn => hn.1

theorem hR (D : ThirteenJoinData U S P a) : 591 / 12320 < P (43 / 140) := by
  linarith only [D.hm, Shared.profile_monotone D.hP.toIsProfile
    (by norm_num : (11 : ℝ) / 36 ≤ 43 / 140)]

theorem hT (D : ThirteenJoinData U S P a) : 27 / 500 < P (7 / 23) := by
  linarith only [D.hm, Shared.profile_sub_le D.hP.toIsProfile
    (by norm_num : (7 : ℝ) / 23 ≤ 11 / 36)]

theorem hR' (D : ThirteenJoinData U S P a) : 33 / 598 < P (11 / 36) := by
  linarith only [D.hm]

end ThirteenJoinData

end Erdos361.Reciprocal
