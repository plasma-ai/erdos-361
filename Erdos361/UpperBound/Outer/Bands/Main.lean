module

public import Erdos361.UpperBound.Outer.Bands.Statement
import Erdos361.UpperBound.Outer.Bands.CoupledBands
import Erdos361.UpperBound.Outer.Bands.High
import Erdos361.UpperBound.Outer.Bands.ScalarComplete
import Mathlib.Tactic.NormNum

/-! # Assembly of the reciprocal-band upper bounds -/

@[expose] public section

namespace Erdos361

/-- The unconditional upper bound through the right endpoint of band 225. -/
theorem outerHighBandsSemigroupUpper :
    ∀ s : ℝ, 1 / 550 ≤ s → s ≤ 1 / 225 → SemigroupUpperAt s := by
  intro s hlo hhi
  obtain ⟨k, hk, -, hks, hks'⟩ :=
    exists_band_of_bounded_cutoff (k₀ := 225) (k₁ := 549) (by norm_num) (by norm_num)
      (by norm_num at hlo ⊢; exact hlo) hhi
  exact semigroupUpperAt_of_225_le hk hks hks'

/-- The unconditional high-band result for rational cutoffs and targets divisible by six. -/
theorem rationalCutoffUpper_on_highBands :
    ∀ q : ℚ, 1 / 550 ≤ q → q ≤ 1 / 225 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hlo : (1 / 550 : ℝ) ≤ q := by
    simpa using (Rat.cast_le.mpr hq : ((1 / 550 : ℚ) : ℝ) ≤ (q : ℝ))
  have hhi : (q : ℝ) ≤ 1 / 225 := by
    simpa using (Rat.cast_le.mpr hq' : (q : ℝ) ≤ ((1 / 225 : ℚ) : ℝ))
  obtain ⟨N, hN⟩ := outerHighBandsSemigroupUpper q hlo hhi ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

/-- The rank bands 10–17 and the remaining scalar bands 18–224, together with
the unconditional analytic range, give the full outer band statement. -/
theorem outerBandsSemigroupUpper_of_bandBounds
    (hrank : ∀ k : ℕ, 10 ≤ k → k ≤ 17 → SemigroupUpperOnBand k)
    (hscalar : ∀ k : ℕ, 18 ≤ k → k ≤ 224 → SemigroupUpperOnBand k) :
    OuterBandsSemigroupUpper := by
  intro s hlo hhi
  obtain ⟨k, hk, -, hks, hks'⟩ :=
    exists_band_of_bounded_cutoff (k₀ := 10) (k₁ := 549) (by norm_num) (by norm_num)
      (by norm_num at hlo ⊢; exact hlo) hhi
  rcases le_or_gt k 17 with h | h
  · exact hrank k hk h s hks hks'
  rcases le_or_gt k 224 with h' | h'
  · exact hscalar k h h' s hks hks'
  exact semigroupUpperAt_of_225_le h' hks hks'

/-- The unconditional upper bound through the right endpoint of band 18. -/
theorem outerScalarHighBandsSemigroupUpper :
    ∀ s : ℝ, 1 / 550 ≤ s → s ≤ 1 / 18 → SemigroupUpperAt s := by
  intro s hlo hhi
  obtain ⟨k, hk, -, hks, hks'⟩ :=
    exists_band_of_bounded_cutoff (k₀ := 18) (k₁ := 549) (by norm_num) (by norm_num)
      (by norm_num at hlo ⊢; exact hlo) hhi
  rcases le_or_gt k 224 with h | h
  · exact semigroupUpperOnBand_of_scalar hk h s hks hks'
  · exact semigroupUpperAt_of_225_le h hks hks'

/-- The unconditional scalar and high range for rational cutoffs and six-divisible targets. -/
theorem rationalCutoffUpper_on_scalarHighBands :
    ∀ q : ℚ, 1 / 550 ≤ q → q ≤ 1 / 18 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hlo : (1 / 550 : ℝ) ≤ q := by
    simpa using (Rat.cast_le.mpr hq : ((1 / 550 : ℚ) : ℝ) ≤ (q : ℝ))
  have hhi : (q : ℝ) ≤ 1 / 18 := by
    simpa using (Rat.cast_le.mpr hq' : (q : ℝ) ≤ ((1 / 18 : ℚ) : ℝ))
  obtain ⟨N, hN⟩ := outerScalarHighBandsSemigroupUpper q hlo hhi ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

/-- Only the eight coupled bands remain as hypotheses in the full assembly. -/
theorem outerBandsSemigroupUpper_of_rankBounds
    (hrank : ∀ k : ℕ, 10 ≤ k → k ≤ 17 → SemigroupUpperOnBand k) : OuterBandsSemigroupUpper :=
  outerBandsSemigroupUpper_of_bandBounds hrank fun _ hk hk' => semigroupUpperOnBand_of_scalar hk hk'

/-- The unconditional upper bound on every cutoff from one five-hundred-fiftieth to one tenth. -/
theorem outerBandsSemigroupUpper : OuterBandsSemigroupUpper :=
  outerBandsSemigroupUpper_of_rankBounds fun _ hk hk' => semigroupUpperOnBand_of_coupledBands hk hk'

end Erdos361
