module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Equality on the rising order-eleven segment above three tenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

structure ElevenSideData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)
  hl : 3 / 10 < s
  hu : s ≤ 43 / 140
  ha : 0 < a
  hb : a ≤ 327 / 5000
  hm : P s = Row21.bound s
  hlow : P (3 / 10) < 3 / 55

namespace ElevenSideData

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem hD (D : ElevenSideData U S P a s) : ∀ᶠ n in U, 420 ∣ n :=
  D.hS.mono fun _ hn => hn.1

theorem hR (D : ElevenSideData U S P a s) : 591 / 12320 < P (43 / 140) := by
  have hm := D.hm
  unfold Row21.bound at hm
  linarith only [hm, D.hl, Shared.profile_monotone D.hP.toIsProfile D.hu]

theorem hT (D : ElevenSideData U S P a s) (hs : s ≤ 7 / 23) : 3 / 55 < P (7 / 23) := by
  have hm := D.hm
  unfold Row21.bound at hm
  linarith only [hm, D.hl, Shared.profile_monotone D.hP.toIsProfile hs]

theorem hR' (D : ElevenSideData U S P a s) (hs : 7 / 23 < s) : 71 / 1265 < P (43 / 140) := by
  have hm := D.hm
  unfold Row21.bound at hm
  linarith only [hm, hs, Shared.profile_monotone D.hP.toIsProfile D.hu]

end ElevenSideData

end Erdos361.Reciprocal
