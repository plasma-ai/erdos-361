module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FinalMidPhase
import Erdos361.Exact.FinalMidPoint12
import Erdos361.Exact.FinalMidPoint14
import Erdos361.Exact.FinalMidPoint15
import Erdos361.Exact.FinalMidPoint21
import Erdos361.Exact.FinalMidPoint49
import Erdos361.Exact.FinalMidWindows
import Erdos361.Exact.FinalPair
import Mathlib.Tactic.Linarith

/-! # Exclusion on the two middle ranges at the second switch -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 800000 in
/-- The strict windows, their five equality points and the six signed phase intervals. -/
theorem final_mid (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28)
    (ha : (1 / 24 ≤ a ∧ a ≤ 783 / 10000) ∨ (4 / 49 ≤ a ∧ a ≤ 4633 / 50000)) : False := by
  have ha₀ : 1 / 25 ≤ a := by rcases ha with h | h <;> linarith [h.1]
  have hcap := final_leastWindowPairCap hP hclass hm ha₀
  have hw := final_mid_windows hP hcap hm
  have hg := final_mid_phase hP hclass hm
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases lt_or_ge a (3 / 70) with h | h
    · exact hw (by left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 23) with h | h
    · exact hw (by right; left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 357) with h | h
    · exact hw (by (iterate 2 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_trichotomy a (1 / 21) with h | h | h
    · exact hw (by (iterate 3 right); left; exact ⟨by linarith, by linarith⟩)
    · subst a
      exact final_mid_point_21 hP hclass hm hcap
    rcases le_or_gt a (16 / 315) with h | h
    · exact hw (by (iterate 4 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_or_ge a (3 / 56) with h | h
    · exact hw (by (iterate 5 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 18) with h | h
    · exact hg (by left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 273) with h | h
    · exact hw (by (iterate 6 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_or_ge a (3 / 49) with h | h
    · exact hw (by (iterate 7 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (4 / 63) with h | h
    · exact hg (by right; left; exact ⟨by linarith, by linarith⟩)
    rcases lt_trichotomy a (1 / 15) with h | h | h
    · exact hw (by (iterate 8 right); left; exact ⟨by linarith, by linarith⟩)
    · subst a
      exact final_mid_point_15 hP hclass hm hcap
    rcases le_or_gt a (16 / 231) with h | h
    · exact hw (by (iterate 9 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_trichotomy a (1 / 14) with h | h | h
    · exact hw (by (iterate 10 right); left; exact ⟨by linarith, by linarith⟩)
    · subst a
      exact final_mid_point_14 hP hclass hm hcap
    rcases lt_or_ge a (2 / 27) with h | h
    · exact hw (by (iterate 11 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (19 / 252) with h | h
    · exact hg (by (iterate 2 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_or_ge a (23 / 294) with h | h
    · exact hw (by (iterate 12 right); left; exact ⟨by linarith, by linarith⟩)
    exact hg (by (iterate 3 right); left; exact ⟨by linarith, by linarith⟩)
  · rcases h₁.eq_or_lt with h | h
    · subst a
      exact final_mid_point_49 hP hclass hm hcap
    rcases lt_trichotomy a (1 / 12) with h | h | h
    · exact hw (by (iterate 13 right); left; exact ⟨by linarith, by linarith⟩)
    · subst a
      exact final_mid_point_12 hP hclass hm hcap
    rcases le_or_gt a (16 / 189) with h | h
    · exact hw (by (iterate 14 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_or_ge a (3 / 35) with h | h
    · exact hw (by (iterate 15 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (19 / 210) with h | h
    · exact hg (by (iterate 4 right); left; exact ⟨by linarith, by linarith⟩)
    rcases lt_or_ge a (23 / 252) with h | h
    · exact hw (by (iterate 16 right); exact ⟨by linarith, by linarith⟩)
    exact hg (by (iterate 5 right); exact ⟨by linarith, by linarith⟩)


end Erdos361.Reciprocal
