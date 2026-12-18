module

public import Erdos361.EndpointTable
public import Erdos361.GridTable
public import Erdos361.RealParameters
public import Erdos361.UniformGridMasks

/-!
# The rational and real gcd tables

For `c ≥ 1` the exact formula gives a constant table
(`gcd_table_approximation_of_one_le`). For `0 < c < 1`, the uniform grid masks of
`exists_uniform_grid_masks` and the rational scores of `gcd_table_of_grid_masks`
give the table. `real_gcd_table_approximation_of_rat` transfers the rational
theorem to real parameters.
-/

@[expose] public section

namespace Erdos361

/-- A finite table indexed by the greatest common divisor with a fixed period
approximates the normalized maximum on every sufficiently large input. -/
theorem gcd_table_approximation_proved (c ε : ℚ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  by_cases hc1 : 1 ≤ c
  · exact gcd_table_approximation_of_one_le c ε hc1 hε
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨D, H, hD, hH, d, K, l, r, γ, hγ, N, hN, hcover, hrepair⟩ :=
    exists_uniform_grid_masks hc (lt_of_not_ge hc1) (half_pos hεr)
  let : NeZero D := hD
  let : NeZero H := hH
  exact gcd_table_of_grid_masks (D := D) (H := H) (d := d) (K := K) (l := l) (r := r)
    c ε (half_lt_self hεr) hγ hN hcover hrepair

/-- Every positive real parameter and tolerance also admit a rational table. -/
theorem real_gcd_table_approximation_proved (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - table (n.gcd Q)| ≤ ε :=
  real_gcd_table_approximation_of_rat gcd_table_approximation_proved c ε hc hε

end Erdos361
