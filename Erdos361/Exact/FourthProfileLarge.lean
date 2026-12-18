module

public import Erdos361.Exact.FourthProfileDefs
import Erdos361.Exact.FourthProfileBounds
import Erdos361.Exact.FourthProfileOdd
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Extending the four large-minimum shapes from seven thirtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Monotonicity and the unit slope bound force equality at the common
join. The reflected sums and the odd-class test then rule out every
shape that cannot persist to the chosen cutoff. -/
theorem fourth_large_case {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s l b : ℝ} {p : ℕ} (hP : StandingProfile U S P a)
    (hc : FourthCase U p l b) (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (htrim : 1 / 30 ≤ P (7 / 30) → P (7 / 30) = 1 / 30 ∧ FourthJoinShape U S P)
    (hm : fourthProfileMass s p l b ≤ P s) :
    P s = fourthProfileMass s p l b ∧ FourthProfileShape U S P s p l b := by
  obtain ⟨hm₁, hm₂, hleft, hright⟩ := hc.mass s
  have hmono := profile_monotone hP.toIsProfile
  have hjoin : 1 / 30 ≤ P (7 / 30) := by
    rcases le_total s (7 / 30) with h | h
    · exact hm₁.trans (hm.trans (hmono h))
    · linarith only [hm, hm₂, profile_sub_le hP.toIsProfile h]
  obtain ⟨he, hcases⟩ := htrim hjoin
  have hs : P s = fourthProfileMass s p l b := by
    rcases le_total s (7 / 30) with h | h
    · linarith only [he, hm, hm₁, hmono h]
    · linarith only [he, hm, hm₂, profile_sub_le hP.toIsProfile h]
  refine ⟨hs, ?_⟩
  have hf (h : P (1 / 5) - P (1 / 6) = 1 / 30 ∨ P (1 / 9) - P (1 / 10) = 1 / 90) :
      s ≤ l := by
    apply hleft
    linarith only [hs, he, hmono hu.le, fourth_join_reflection hP h, hm₁]
  rcases hcases with h | h | ⟨μ, lam, hL, hmμ, hlam⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hf (Or.inl h), h⟩
  · have heq : P s - P (1 / 5) = s - 1 / 5 := by
      linarith only [hm₂, hs, he, h, profile_sub_le hP.toIsProfile hl.le]
    exact Or.inr (Or.inr (Or.inl ⟨hright (by linarith only [he, h, hs, heq]), heq⟩))
  · have heq : s = 7 / 30 := by
      rcases lt_trichotomy s (7 / 30) with h | h | h
      · linarith only [hm₁, hs, he, fourth_odd_left hP hL hmμ hlam (by linarith) h]
      · exact h
      · exact (fourth_odd_right hP hL hmμ hlam h hu
          (by linarith only [he, hm₂, hs, profile_sub_le hP.toIsProfile h.le])).elim
    have hsl := hleft (by rw [← hs, heq, he])
    have hp : p = 9 := by
      rcases hc with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · linarith only [h, hsl, heq]
      · linarith only [h, hsl, heq]
      · exact h
    subst s
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, rfl, μ, lam, hL, hmμ, hlam⟩))))
  · have hle : 2 / 9 ≤ s := by
      by_contra! h
      have hsub := profile_sub_le hP.toIsProfile hl.le
      have htop := hmono (show (2 : ℝ) / 9 ≤ 7 / 30 by linarith)
      linarith only [hs, he, h₂, hsub, htop, h, hm₁]
    exact Or.inr (Or.inl ⟨hle, hf (Or.inr h₁), h₁⟩)

end Erdos361.Reciprocal
