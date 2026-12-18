module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Donor comparisons at 79/280

A compatible translated interval cannot contain the target in its interior.
Use those alternatives successively, keeping equality at either endpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxHeartbeats 800000 in
/-- A surviving prefix gives a twofold interval crossing the period gap,
a shorter prefix for the eightfold test, or the full first band. -/
theorem two_band_donor_check {a v p : ℝ} {i d k : ℕ}
    (hi : i = 2 ∧ 9 / 140 < a ∧ a < 22 / 245 ∧ p = 1 / 20 - a / 2 ∨
      i = 1 ∧ 1 / 10 ≤ a ∧ a ≤ 9 / 70 ∧ p = 1 / 56)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d * k ≤ 5)
    (hlo : (d : ℝ) * k * p ≤ v) (hhi : v ≤ 79 / 280 - ((i : ℝ) + 1) * a)
    (hgate : 23 / 280 ≤ a → (i : ℝ) * a + v ≤ 4 * (79 / 280 - a - 1 / 20) / 3)
    (hmiss : ∀ h : ℕ, 2 * k ≤ h → d ∣ h →
      1 ≤ (h : ℝ) * a + 2 * (k : ℝ) * v - (k : ℝ) * (k + 1) * d * p ∨
      (h : ℝ) * a + (h - 2 * (k : ℝ)) * v + (k : ℝ) * (k + 1) * d * p ≤ 1) :
    (k = 1 ∧ 23 / 280 < a ∧ 2 * a + 2 * v - 2 * d * p < 1 / 5 ∧
      1 / 5 ≤ 2 * a + 2 * d * p) ∨
    (9 / 70 ≤ a + v ∧ a + v < 1 / 5 ∧ 79 / 280 - 2 * a - v < 2 * (1 / 20 - (a + v) / 4) ∧
      9 * a + v + 2 * ((79 / 280 - 2 * a - v) - (1 / 20 - (a + v) / 4)) < 1 ∧
      1 < 9 * a + v + 8 * (1 / 20 - (a + v) / 4)) ∨
    (a = 1 / 8 ∧ v = 1 / 56 ∧ p = 1 / 56) := by
  have hcap : (i : ℝ) * a + v ≤ 4 * (79 / 280 - a - 1 / 20) / 3 := by
    rcases le_total (23 / 280) a with h | h
    · exact hgate h
    · linarith only [hhi, h]
  have h₄ : d * k ≤ 4 := by
    by_contra! h
    have he : d * k = 5 := by omega
    have he' : (d : ℝ) * k = 5 := by exact_mod_cast he
    rw [he'] at hlo
    rcases hi with ⟨rfl, ha, hb, hp⟩ | ⟨rfl, ha, hb, hp⟩ <;> norm_num at hhi <;> linarith
  have hd₄ := (Nat.le_mul_of_pos_right d hk).trans h₄
  have hk₄ := (Nat.le_mul_of_pos_left k hd).trans h₄
  rcases hi with ⟨rfl, ha, hb, hp⟩ | ⟨rfl, ha, hb, hp⟩
  · -- Two periods. Steps two and three leave the interval across one fifth.
    norm_num at hhi hcap
    left
    interval_cases d <;> interval_cases k <;> try omega
    · have h₁₁ := hmiss 11 (by decide) (by decide)
      have h₁₂ := hmiss 12 (by decide) (by decide)
      have h₁₃ := hmiss 13 (by decide) (by decide)
      norm_num at hlo h₁₁ h₁₂ h₁₃
      have := h₁₁.resolve_left (by linarith)
      have := h₁₂.resolve_left (by linarith)
      rcases h₁₃ with h | h <;> linarith
    · have h₁₁ := hmiss 11 (by decide) (by decide)
      norm_num at hlo h₁₁
      rcases h₁₁ with h | h <;> linarith
    · have h₁₀ := hmiss 10 (by decide) (by decide)
      norm_num at hlo h₁₀
      rcases h₁₀ with h | h <;> linarith
    · have h₁₀ := hmiss 10 (by decide) (by decide)
      norm_num at hlo h₁₀
      rcases h₁₀ with h | h <;> linarith
    · have h₁₀ := hmiss 10 (by decide) (by decide)
      have h₁₂ := hmiss 12 (by decide) (by decide)
      norm_num at hlo h₁₀ h₁₂ ⊢
      have := h₁₀.resolve_left (by linarith)
      have := h₁₂.resolve_right (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h₁₀ := hmiss 10 (by decide) (by decide)
      norm_num at hlo h₁₀
      rcases h₁₀ with h | h <;> linarith
    · have h₉ := hmiss 9 (by decide) (by decide)
      have h₁₂ := hmiss 12 (by decide) (by decide)
      norm_num at hlo h₉ h₁₂ ⊢
      have := h₉.resolve_left (by linarith)
      have := h₁₂.resolve_right (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h₁₂ := hmiss 12 (by decide) (by decide)
      norm_num at hlo h₁₂
      rcases h₁₂ with h | h <;> linarith
  · -- One period. A span of at least four mass units already suffices
    -- for the second prefix, regardless of the step.
    norm_num at hhi hcap
    right
    by_cases he : d * k = 4
    · have he' : (d : ℝ) * k = 4 := by exact_mod_cast he
      rw [he'] at hlo
      left
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have h₃ : d * k ≤ 3 := by omega
    have hd₃ := (Nat.le_mul_of_pos_right d hk).trans h₃
    have hk₃ := (Nat.le_mul_of_pos_left k hd).trans h₃
    interval_cases d <;> interval_cases k <;> try omega
    · have h₉ := hmiss 9 (by decide) (by decide)
      have h₈ := hmiss 8 (by decide) (by decide)
      norm_num at hlo h₉ h₈
      have := h₉.resolve_right (by linarith)
      have := h₈.resolve_right (by linarith)
      exact Or.inr ⟨by linarith, by linarith, hp⟩
    · have h₈ := hmiss 8 (by decide) (by decide)
      norm_num at hlo h₈
      rcases h₈ with h | h <;> linarith
    · have h₇ := hmiss 7 (by decide) (by decide)
      have h₈ := hmiss 8 (by decide) (by decide)
      norm_num at hlo h₇ h₈
      have := h₇.resolve_left (by linarith)
      have := h₈.resolve_right (by linarith)
      left
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have h₈ := hmiss 8 (by decide) (by decide)
      norm_num at hlo h₈
      rcases h₈ with h | h <;> linarith
    · have h₉ := hmiss 9 (by decide) (by decide)
      norm_num at hlo h₉
      rcases h₉ with h | h <;> linarith

end Erdos361.Reciprocal
