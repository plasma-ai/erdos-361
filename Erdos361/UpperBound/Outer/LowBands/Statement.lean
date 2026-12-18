module

public import Erdos361.UpperBound.Outer.Bands.Statement
import Mathlib.Tactic.NormNum

/-! # The outer upper bound on bands five through nine -/

@[expose] public section

namespace Erdos361

/-- The semigroup upper bound on all cutoffs from one tenth to one fifth. -/
def OuterLowBandsSemigroupUpper : Prop :=
  ∀ s : ℝ, 1 / 10 ≤ s → s ≤ 1 / 5 → SemigroupUpperAt s

/-- Bands five through nine cover the cutoffs from one tenth to one fifth. -/
theorem outerLowBandsSemigroupUpper_of_bands
    (h : ∀ k : ℕ, 5 ≤ k → k ≤ 9 → SemigroupUpperOnBand k) : OuterLowBandsSemigroupUpper := by
  intro s hlo hhi
  obtain ⟨k, hk, hk', hks, hks'⟩ :=
    exists_band_of_bounded_cutoff (k₀ := 5) (k₁ := 9) (by norm_num) (by norm_num)
      (by norm_num at hlo ⊢; exact hlo) hhi
  exact h k hk hk' s hks hks'

/-- The low-band upper bound gives the same estimate for rational cutoffs and targets
divisible by six, in the form used by the low-cutoff reduction. -/
theorem rationalCutoffUpper_of_outerLowBandsSemigroupUpper (h : OuterLowBandsSemigroupUpper) :
    ∀ q : ℚ, 1 / 10 ≤ q → q ≤ 1 / 5 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hlo : (1 / 10 : ℝ) ≤ q := by
    simpa using (Rat.cast_le.mpr hq : ((1 / 10 : ℚ) : ℝ) ≤ (q : ℝ))
  have hhi : (q : ℝ) ≤ 1 / 5 := by
    simpa using (Rat.cast_le.mpr hq' : (q : ℝ) ≤ ((1 / 5 : ℚ) : ℝ))
  obtain ⟨N, hN⟩ := h q hlo hhi ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

end Erdos361
