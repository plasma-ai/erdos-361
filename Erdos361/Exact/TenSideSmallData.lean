module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Profiles on the order-thirteen ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

structure TenSideSmallData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  hl : 133 / 440 ≤ s
  hu : s < 11 / 36
  ha : 0 ≤ a
  hm : P s = (4 * s - 1 / 2) / 13

namespace TenSideSmallData

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem hD (D : TenSideSmallData U S P a s) : ∀ᶠ n in U, 4620 ∣ n :=
  D.hS.mono fun _ hn => hn.1

theorem hR (D : TenSideSmallData U S P a s) : 591 / 12320 < P (43 / 140) := by
  linarith only [D.hl, D.hm, Shared.profile_monotone D.hP.toIsProfile
    (show s ≤ 43 / 140 by linarith only [D.hu])]

theorem hT (D : TenSideSmallData U S P a s) : 27 / 500 < P (7 / 23) := by
  rcases le_total s (7 / 23) with h | h
  · linarith only [D.hl, D.hm, Shared.profile_monotone D.hP.toIsProfile h]
  · linarith only [D.hu, D.hm, Shared.profile_sub_le D.hP.toIsProfile h]

theorem hR' (D : TenSideSmallData U S P a s) (hs : 7 / 23 < s) :
    33 / 598 < P (11 / 36) := by
  linarith only [D.hm, hs, Shared.profile_monotone D.hP.toIsProfile D.hu.le]

end TenSideSmallData

end Erdos361.Reciprocal
