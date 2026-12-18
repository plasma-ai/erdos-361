module

public import Erdos361.Exact.NinthsControl
import Erdos361.Exact.NinthsHigh
import Erdos361.Exact.NinthsLow
import Erdos361.Exact.NinthsMid
import Erdos361.Exact.NinthsOdd
import Erdos361.Exact.NinthsPair
import Erdos361.Exact.NinthsPure
import Erdos361.Exact.NinthsSmall
import Erdos361.Exact.NinthsTrim
import Erdos361.Exact.NinthsZero

/-! # Classification at four ninths on every multiple of 210 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- With zero minimum scale the order-eleven alternative must refer
to the original monoids. Only the positive case uses trimming. -/
theorem ninths_profile : NinthsProfile := by
  intro U S P a hP hS ha hm
  have D : NinthsData U S P a := ⟨hP, hS, ha, hm⟩
  rcases ha.eq_or_lt with h | h
  · subst a
    right
    right
    by_cases h11 : (∀ᶠ n in U, ¬ 11 ∣ n) ∧
        ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (4 / 9) 11 μ lam ∧ μ 0 = 4 / 9
    · exact Or.inr h11
    exact Or.inl (ninths_zero D (ninths_pair D (ninths_odd D) fun h => h11 h.2))
  obtain ⟨T, b, E, hp, hab⟩ := ninths_trim D
  have hb := h.trans_le hab
  have hc : NinthsCap U T P := ninths_pair E (ninths_odd E) fun he => hb.ne' he.1
  rcases lt_or_ge b (2 / 21) with h₁ | h₁
  · exact (ninths_small E hc hp hb h₁).elim
  rcases lt_or_ge b (1 / 9) with h₂ | h₂
  · exact Or.inr (Or.inl (ninths_low E hc h₁ h₂))
  rcases lt_or_ge b (2 / 15) with h₃ | h₃
  · exact (ninths_mid E hc h₂ h₃).elim
  rcases lt_or_ge b (1 / 6) with h₄ | h₄
  · exact (ninths_pure E hc h₃ h₄).elim
  exact Or.inl (ninths_high E h₄)

end Erdos361.Reciprocal
