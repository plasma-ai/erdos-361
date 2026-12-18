module

public import Erdos361.Exact.SquareRootLower
import Erdos361.Exact.CorrectionSlope
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# The square-root correction from finitely many possible leading terms

For fixed c a count may come from any one of finitely many linear
expressions up to bounded error, or from the interval with its initial
segment. Which row applies may depend arbitrarily on the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Bounded error after the two terms on targets satisfying P. -/
def SquareRootBound (c : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, P n →
    |(maximumSizeReal c n : ℝ) - (leadingCoefficient c n * n + squareRootCorrection c n)| ≤ C

/-- Even if the table chooses a linear row at a tie, the interval
construction supplies the lower bound including the correction. -/
theorem square_root_of_rows {c : ℝ} (hc : 0 < c) {P : ℕ → Prop} (S : Finset ℝ) (C : ℝ)
    (hrows : ∀ᶠ n : ℕ in atTop, P n →
      (∃ a ∈ S, |(maximumSizeReal c n : ℝ) - a * n| ≤ C) ∨
        (c < 1 / 2 ∧ |(maximumSizeReal c n : ℝ) -
          (intervalSlope c * n + intervalRoot c n)| ≤ C)) :
    SquareRootBound c P := by
  obtain ⟨D, hD⟩ := square_root_lower hc
  have hlin : ∀ᶠ n : ℕ in atTop, ∀ a ∈ S,
      |(maximumSizeReal c n : ℝ) - a * n| ≤ C → leadingCoefficient c n = a := by
    apply (eventually_all_finset S).mpr
    intro a _
    simpa only [zero_mul, mul_zero, Real.sqrt_zero, add_zero] using correction_slope hc a 0 C
  have hint := correction_slope hc (intervalSlope c) (1 - (⌊1 / c⌋₊ : ℝ) * c) C
  refine ⟨max C D, ?_⟩
  filter_upwards [hD, hlin, hint, hrows] with n hl h₁ h₂ h
  intro hn
  refine abs_le.mpr ⟨by linarith only [hl, le_max_right C D], ?_⟩
  rcases h hn with ⟨a, ha, hbound⟩ | ⟨hs, hbound⟩
  · rw [h₁ a ha hbound]
    linarith only [(abs_le.mp hbound).2, squareRootCorrection_nonneg c n, le_max_left C D]
  · have he := h₂ hbound
    rw [squareRootCorrection, ite_eq_left ⟨hs, he⟩, he]
    exact (abs_le.mp hbound).2.trans (le_max_left C D)

/-- Counts within bounded error of a finite set of linear expressions. -/
theorem square_root_of_linear {c : ℝ} (hc : 0 < c) {P : ℕ → Prop}
    (h : ∃ S : Finset ℝ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, P n →
      ∃ a ∈ S, |(maximumSizeReal c n : ℝ) - a * n| ≤ C) :
    SquareRootBound c P := by
  obtain ⟨S, C, h⟩ := h
  apply square_root_of_rows hc S C
  filter_upwards [h] with n hn
  exact fun hp => Or.inl (hn hp)

end Erdos361.Reciprocal
