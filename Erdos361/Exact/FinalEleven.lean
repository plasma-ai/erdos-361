module

public import Erdos361.Exact.FinalElevenPair
public import Erdos361.Exact.FinalControl
import Erdos361.Exact.FinalModElevenWindows
import Erdos361.Exact.FinalElevenWindows
import Erdos361.Exact.FinalElevenZone
import Erdos361.Exact.FinalPackingSliver
import Erdos361.Exact.FinalElevenBT
import Erdos361.Exact.FinalElevenQuarter
import Erdos361.Exact.FinalElevenThree
import Erdos361.Exact.FinalSixfold
import Erdos361.Exact.FinalRampTerminal
import Erdos361.Exact.FinalScale
import Mathlib.Tactic.Linarith

/-!
# The possible equality profiles on the last order-eleven interval

The small scales give the zero label. Above the packing region the
only equality is the order-seven band at the left endpoint.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The sliver is excluded, as is the upper edge at 27/250. -/
def FinalPackingRange (s a : ℝ) : Prop :=
  (18 - 24 * s) / 77 ≤ a ∧ (4 * s - 1) / 8 < a ∧
    a ≤ (24 * s - 7) / 33 ∧ a < 27 / 250

/-- Every equality case outside the remaining packing region has
an admissible shape for the two finite upper bounds. -/
theorem final_eleven_alternatives (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 ≤ s) (hu : s < 4 / 9) (he : P s = (5 * s - 1) / 11) :
    (∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s) ∨
    (s = 61 / 140 ∧ a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56) ∨
    (FinalPackingRange s a ∧ WindowPairCap P a) := by
  rcases le_or_gt a (26 / 525) with h | h
  · exact Or.inl (final_mod_eleven_windows hP hd hs hu.le h he)
  have hcap := final_eleven_windowPairCap hP hd hs hu.le he h.le
  rcases le_or_gt a (2 / 25) with h₁ | h₁
  · exact (final_eleven_windows hP hd hs hu h h₁ he hcap).elim
  rcases lt_or_ge a ((18 - 24 * s) / 77) with h₂ | h₂
  · exact (final_eleven_zone hP hd hs hu h₁.le h₂ he hcap).elim
  rcases le_or_gt a ((4 * s - 1) / 8) with h₃ | h₃
  · exact ((final_packing_sliver_lt hP hd hu h₂ h₃).ne he).elim
  rcases le_or_gt a ((24 * s - 7) / 33) with h₄ | h₄
  · rcases lt_or_ge a (27 / 250) with h₅ | h₅
    · exact Or.inr (Or.inr ⟨⟨h₂, h₃, h₄, h₅⟩, hcap⟩)
    exact ((final_eleven_BT hP hd hcap hs hu h₅ h₄).ne he).elim
  rcases lt_or_ge a (s / 4) with h₅ | h₅
  · exact ((final_eleven_quarter hP hd hcap hs hu h₄ h₅).ne he).elim
  rcases lt_or_ge a (17 / 15 * ((5 * s - 1) / 11)) with h₆ | h₆
  · exact ((final_eleven_three hP hd hcap hs hu.le h₅ h₆).ne he).elim
  rcases hs.eq_or_lt with rfl | hs
  · exact Or.inr (Or.inl ⟨rfl, final_eleven_large hP hd (by linarith) (by linarith)⟩)
  rcases le_or_gt a (17 / 133) with h₇ | h₇
  · rcases le_or_gt s (2468 / 5575) with h₈ | h₈
    · exact ((final_sixfold_lt hP hd hs h₈ h₆ h₇).ne he).elim
    exact ((final_ramp_terminal hP hd h₈ hu (by linarith) h₇).ne he).elim
  exact ((final_ramp_large hP hd hs hu h₇.le).ne he).elim

end Erdos361.Reciprocal
