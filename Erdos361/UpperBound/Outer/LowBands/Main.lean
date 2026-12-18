module

public import Erdos361.UpperBound.Outer.LowBands.Statement
public import Erdos361.UpperBound.Outer.Main
public import Erdos361.UpperBound.Outer.Bands.Main

/-! # The outer upper bound through one fifth

The outer theorem covers `(0, 1 / 550]`, the reciprocal bands ten through 549 cover
`[1 / 550, 1 / 10]`, and bands five through nine cover `[1 / 10, 1 / 5]`. The middle law starts
at `1 / 5`, so the final assembly needs exactly the range `(0, 1 / 5]` from this side. -/

@[expose] public section

namespace Erdos361

/-- The semigroup upper bound on every cutoff in `(0, 1 / 5]`. -/
def OuterThroughFifthSemigroupUpper : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 5 → SemigroupUpperAt s

/-- Bands five through nine complete the outer range through one fifth. -/
theorem outerThroughFifthSemigroupUpper_of_lowBands (h : OuterLowBandsSemigroupUpper) :
    OuterThroughFifthSemigroupUpper := by
  intro s hs hhi
  rcases le_or_gt s (1 / 550) with h₁ | h₁
  · exact outerSemigroupUpper s hs h₁
  rcases le_or_gt s (1 / 10) with h₂ | h₂
  · exact outerBandsSemigroupUpper s h₁.le h₂
  exact h s h₂.le hhi

/-- With bands five through nine, the rational upper bound for targets divisible by six holds
at every cutoff in `(0, 1 / 5]`. -/
theorem rationalCutoffUpper_through_fifth_of_lowBands (h : OuterLowBandsSemigroupUpper) :
    ∀ q : ℚ, 0 < q → q ≤ 1 / 5 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hhi : (q : ℝ) ≤ 1 / 5 := by
    simpa using (Rat.cast_le.mpr hq' : (q : ℝ) ≤ ((1 / 5 : ℚ) : ℝ))
  obtain ⟨N, hN⟩ := outerThroughFifthSemigroupUpper_of_lowBands h q hpos hhi ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

end Erdos361
