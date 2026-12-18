module

public import Erdos361.UpperBound.MiddleEquivalence
public import Erdos361.UpperBound.SemigroupReduction
import Mathlib.Tactic.Linarith

/-! # Assembly of the middle and outer bounds

The outer bound controls the cutoffs through `1/5`. The middle law gives
the explicit bound above that cutoff. The existing low-cutoff reduction
then gives the formula for every positive cutoff. -/

@[expose] public section

namespace Erdos361

/-- The middle law and the outer upper bound give the explicit leading term at every cutoff. -/
theorem generalLeadingTerm_of_middle_and_outerUpper (hmiddle : MiddleLeadingTerm)
    (houter : ∀ s : ℝ, 0 < s → s ≤ 1 / 5 → SemigroupUpperAt s) : GeneralLeadingTerm := by
  refine generalLeadingTerm_iff_lowCutoffUpper.mpr (lowCutoffUpper_iff_semigroup.mpr ?_)
  intro s hs hhalf
  rcases le_or_gt s (1 / 5) with hsmall | hmiddleCutoff
  · exact houter s hs hsmall
  intro ε hε
  obtain ⟨N, hN⟩ := middleLeadingTerm_lowCutoffCandidate hmiddle hmiddleCutoff.le hhalf hε
  refine ⟨max N 1, fun n hn S hmiss => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from (le_max_right N 1).trans hn)
  have hnormalized : (maximumSizeReal s n : ℝ) / n ≤ lowCutoffCandidate s n + ε := by
    have h := (abs_le.mp (hN n ((le_max_left N 1).trans hn))).2
    linarith
  have hprefix := (repetitionMaximum_le_iff_semigroupPrefixCard_le ⌊s * n⌋₊ n _).mp le_rfl S hmiss
  have hmaximum := hprefix.trans (repetitionMaximum_le_intervalMaximumSize ⌊s * n⌋₊ n)
  have hscaled := (div_le_iff₀ hn0).mp hnormalized
  rw [mul_comm] at hscaled
  exact (Nat.cast_le.mpr hmaximum).trans hscaled

/-- The middle rows remaining after the five direct bounds and the outer bound suffice. -/
theorem generalLeadingTerm_of_rowsAfterFive_and_outerUpper
    (hrows : ∀ r ∈ middleRowsAfterFive, r.Holds)
    (houter : ∀ s : ℝ, 0 < s → s ≤ 1 / 5 → SemigroupUpperAt s) : GeneralLeadingTerm :=
  generalLeadingTerm_of_middle_and_outerUpper (middleLeadingTerm_iff_rowsAfterFive.mpr hrows) houter

end Erdos361
