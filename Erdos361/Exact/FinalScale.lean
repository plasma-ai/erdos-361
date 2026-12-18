module

public import Erdos361.Exact.FinalControl
public import Erdos361.Exact.FinalPair
import Erdos361.Exact.FinalSmall
import Erdos361.Exact.FinalElevenHigh
import Erdos361.Exact.FinalSide
import Erdos361.Exact.FinalW33
import Erdos361.Exact.FinalTerminal
import Erdos361.Exact.FinalLarge
import Erdos361.UpperBound.Anchors.A5.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality at the outer minimum scales of both switches

The first switch is strictly to the left of the second. Once the
minimum reaches the terminal range, monotonicity and the site
bound allow a direct comparison between the two.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At the first switch every competitive scale at least 17/140
forces the complete first band of order seven. -/
theorem final_eleven_large (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (hm : P (61 / 140) = 3 / 28) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  rcases le_or_gt a (17 / 133) with h | h
  · exact final_eleven_high hP hd ha h hm
  have h₀ : 3 / 28 ≤ P (37 / 84) := hm.ge.trans
    (profile_monotone hP.toIsProfile (by norm_num))
  rcases lt_or_ge a (1 / 7) with h₁ | h₁
  · exact ((final_terminal hP hd h.le h₁).not_ge h₀).elim
  obtain ⟨_, hzero, _⟩ := final_large hP hd h₁ h₀
  linarith [profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 3 ≤ 61 / 140)]

/-- Above the first switch the anchor at 37/84 rules out the
whole terminal range, on both sides of that anchor. -/
theorem final_ramp_large (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 < s) (hu : s < 4 / 9) (ha : 17 / 133 ≤ a) :
    P s < (5 * s - 1) / 11 := by
  have hm := A5.profile_le hP hd ha
  rcases le_total s (37 / 84) with h | h
  · linarith [profile_monotone hP.toIsProfile h]
  · linarith [profile_sub_le hP.toIsProfile h]

/-- In the upper range at the second switch, the only possibilities
are the first band of order seven and the terminal interval. -/
theorem final_thirteen_large (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 16 / 147 ≤ a) :
    (a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56) ∨ (a = 1 / 3 ∧ P (1 / 3) = 0) := by
  have hd' : ∀ᶠ n in U, 420 ∣ n := hd.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  rcases lt_or_ge a (1 / 8) with h | h
  · have hcap := final_leastWindowPairCap hP hd hm (by linarith)
    exact (final_side hP hd hcap ha h hm).elim
  rcases le_or_gt a (17 / 133) with h' | h'
  · exact Or.inl (final_w33 hP hd' h h' hm)
  rcases lt_or_ge a (1 / 7) with h₁ | h₁
  · exact ((final_terminal hP hd' h'.le h₁).ne hm).elim
  obtain ⟨he, hz, _⟩ := final_large hP hd' h₁ hm.ge
  exact Or.inr ⟨he, hz⟩

/-- Outside the middle range the classification is unconditional. -/
theorem final_thirteen_outer (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : a ≤ 1 / 24 ∨ 16 / 147 ≤ a) :
    FinalThirteenCases U S P := by
  rcases ha with h | h
  · exact (final_small_classification hP hd hm h).2.2
  rcases final_thirteen_large hP hd hm h with ⟨_, h₁⟩ | ⟨_, h₁⟩
  · exact Or.inl h₁
  · exact Or.inr (Or.inr (Or.inl h₁))

end Erdos361.Reciprocal
