module

public import Erdos361.Exact.ThirteenJoinData
public import Erdos361.UpperBound.General.Labels
import all Erdos361.Exact.ElevenExtendProfile
import Erdos361.Exact.ThirteenJoinDoubled
import Erdos361.Exact.ThirteenJoinGrowth
import Erdos361.Exact.ThirteenJoinLow
import Erdos361.Exact.ThirteenJoinRectangles
import Erdos361.Exact.ThirteenJoinShort
import Erdos361.Exact.ThirteenJoinTerminal
import Erdos361.Exact.ThirteenJoinZero
import Mathlib.Tactic.Linarith

/-!
# The two profiles at eleven thirty-sixths

A zero minimum forces full density in the multiples of thirteen.
A positive minimum forces the interval above one quarter. The
doubled-window bound is common to all four upper ranges below
the scale where the anchor at 67/220 applies.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem join_positive (D : ThirteenJoinData U S P a) : False := by
  rcases le_total a (133 / 5720) with h | h
  · exact thirteen_join_low D h
  have hp := thirteen_join_doubled D h
  rcases le_total a (1 / 25) with h₁ | h₁
  · exact thirteen_join_rectangles D h h₁ hp
  rcases le_total a (59 / 1050) with h₂ | h₂
  · exact thirteen_join_short D h₁ h₂ hp
  rcases le_total a (631 / 10000) with h₃ | h₃
  · exact thirteen_join_growth D h₂ h₃ hp
  · exact thirteen_join_terminal D h₃ hp

theorem thirteen_join_profile (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hm : P (11 / 36) = 1 / 18) :
    P (1 / 4) = 0 ∨ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (11 / 36) 13 μ lam ∧
      μ 0 = 11 / 36 := by
  rcases ha.eq_or_lt with h | h
  · subst a
    exact Or.inr (thirteen_join_zero hP hS hm)
  rcases le_total a (327 / 5000) with hb | hb
  · have D : ThirteenJoinData U S P a := ⟨hP, hS, hm, h, hb⟩
    exact (join_positive D).elim
  · have h420 := hS.mono fun _ hn => And.intro (dvd_trans (by decide : 420 ∣ 4620) hn.1) hn.2
    exact Or.inl (extend_high hP h420 le_rfl (by linarith) hb)

end Erdos361.Reciprocal
