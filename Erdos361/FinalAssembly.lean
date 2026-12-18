module

public import Erdos361.ComputableTableAssembly
public import Erdos361.LimitingProfile
public import Erdos361.RealParameters
public import Erdos361.Reciprocal.Statement
public import Erdos361.UpperBound.ActualNonconvergence
public import Erdos361.UpperBound.Complete
public import Erdos361.UpperBound.LeadingCoefficientLimits
public import Erdos361.UpperBound.LeadingCoefficientPeriod

/-!
# Assembly of the leading-term theorems for Erdős Problem 361

The table and profile results come from `GcdTableAssembly`, `LimitingProfile`
and `ComputableTableAssembly`. The reciprocal bounds apply to both endpoint
conventions. The general upper bound and the constructions give the explicit
coefficient for every positive real cutoff. `ActualNonconvergence` and
`RealParameters` supply the nonconvergence result and the exact formula.
-/

@[expose] public section

namespace Erdos361

/-- One computable function returns a period, a cutoff and a finite gcd table
for every positive rational parameter and tolerance. -/
theorem computed_gcd_table_approximation_proved :
    ∃ run : ComputedTableInput → ComputedTableOutput, Computable run ∧
      ∀ x : ComputedTableInput, 0 < x.1.decode → 0 < x.2.decode →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSize x.1.decode n : ℚ) / n - computedTableAt table (n.gcd Q)| ≤
              x.2.decode := by
  obtain ⟨run, hrun, hrat, _⟩ := computed_gcd_tables_proved
  exact ⟨run, hrun, hrat⟩

/-- A rational approximation to a positive real parameter within one third of
the tolerance suffices to compute a gcd table and its cutoff. -/
theorem computed_real_gcd_table_approximation_proved :
    ∃ run : ComputedTableInput → ComputedTableOutput, Computable run ∧
      ∀ (c : ℝ) (x : ComputedTableInput), 0 < c → 0 < x.1.decode → 0 < x.2.decode →
        |c - (x.1.decode : ℝ)| ≤ (x.2.decode : ℝ) / 3 →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSizeReal c n : ℝ) / n - (computedTableAt table (n.gcd Q) : ℝ)| ≤
              (x.2.decode : ℝ) := by
  obtain ⟨run, hrun, _, hreal⟩ := computed_gcd_tables_proved
  exact ⟨run, hrun, hreal⟩

/-- The leading term at `c = 1 / k` for the inclusive cutoff. -/
theorem reciprocal_leading_term_proved (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSize (1 / (k : ℚ)) n : ℚ) / n - reciprocalCoefficient k n| ≤ ε :=
  Reciprocal.reciprocal_leading_term k ε hk hε

/-- The leading term at `c = 1 / k` for the book's strict cutoff. -/
theorem strict_reciprocal_leading_term_proved (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(strictMaximumSize k n : ℚ) / n - reciprocalCoefficient k n| ≤ ε :=
  Reciprocal.strict_reciprocal_leading_term k ε hk hε

/-- The explicit leading coefficient applies to every positive real cutoff. -/
theorem leading_term_proved : LeadingTerm :=
  leadingTerm_iff_generalLeadingTerm.mpr generalLeadingTerm

end Erdos361
