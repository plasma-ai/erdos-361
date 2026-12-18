module

public import Erdos361.Reciprocal.Lower
public import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith

/-!
# The leading term of Erdős Problem 361 at reciprocal cutoffs

At `c = 1 / k`, the normalized maximum has leading coefficient
`1 / (k * min (leastNondivisor n) (k + 1))`. The same coefficient holds with
the book's strict upper endpoint. The upper bound follows the inverse-theorem
method of Principia Math and Matijasevick, including Alon's good-core step.
The covering step uses Lev's sumset theorem, as suggested in Matijasevick's
Remark 3.2. Song et al. and the Omega Institute also use Lev's theorem.
-/

public section

namespace Erdos361.Reciprocal

/-- The leading term for the catalog's inclusive cutoff. -/
theorem reciprocal_leading_term (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSize (1 / (k : ℚ)) n : ℚ) / n - reciprocalCoefficient k n| ≤ ε := by
  obtain ⟨L, hL, hlower⟩ := reciprocal_leading_term_lower k ε hk hε
  obtain ⟨U, _, hupper⟩ := reciprocal_leading_term_upper k ε hk hε
  refine ⟨max L U, hL.trans_le (le_max_left _ _), fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hlower n ((le_max_left L U).trans hn)]
  · linarith [hupper n ((le_max_right L U).trans hn)]

/-- The leading term for the book's strict cutoff. -/
theorem strict_reciprocal_leading_term (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(strictMaximumSize k n : ℚ) / n - reciprocalCoefficient k n| ≤ ε := by
  obtain ⟨L, hL, hlower⟩ := strict_reciprocal_leading_term_lower k ε hk hε
  obtain ⟨U, _, hupper⟩ := reciprocal_leading_term_upper k ε hk hε
  refine ⟨max L U, hL.trans_le (le_max_left _ _), fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hlower n ((le_max_left L U).trans hn)]
  · have hle : (strictMaximumSize k n : ℚ) / n ≤ (maximumSize (1 / (k : ℚ)) n : ℚ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (strictMaximumSize_le_maximumSize k n))
        (Nat.cast_nonneg n)
    linarith [hupper n ((le_max_right L U).trans hn)]

end Erdos361.Reciprocal
