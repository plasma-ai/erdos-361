module

public import Erdos361.EndpointWitness
public import Erdos361.LargeParameter
public import Erdos361.MiddleThirdWitness
public import Erdos361.ParameterBounds
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

private theorem maximumSize_one (n : ℕ) (hn : 0 < n) : maximumSize 1 n = n / 2 := by
  rw [maximumSize_eq_of_one_le (c := 1) le_rfl hn]
  simp only [one_mul, Nat.floor_natCast]
  omega

private theorem endpoint_upper_bounds {c : ℚ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    (maximumSize c n : ℚ) / n ≤ c ∧ (maximumSize c n : ℚ) / n ≤ 1 / 2 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right hc1 hnq.le)
  have hmono : maximumSize c n ≤ maximumSize 1 n := by
    simpa only [Nat.sub_eq_zero_of_le hfloor, Nat.add_zero] using
      maximumSize_le_of_endpoint_change 1 c n
  rw [maximumSize_one n hn] at hmono
  constructor
  · apply (div_le_iff₀ hnq).mpr
    exact (Nat.cast_le.mpr (maximumSize_le c n)).trans (Nat.floor_le (mul_nonneg hc hnq.le))
  · apply (div_le_iff₀ hnq).mpr
    have hdouble : (2 : ℚ) * maximumSize c n ≤ n := by
      exact_mod_cast (show 2 * maximumSize c n ≤ n by omega)
    linarith

/-- The period-one entry `c/2` approximates the normalized maximum at both
ends of the unit parameter interval. The last term accounts for rounding. -/
theorem normalized_error_le_endpoint_bound {c : ℚ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    |(maximumSize c n : ℚ) / n - c / 2| ≤ min (c / 2) ((1 - c) / 2 + (3 / 2) / n) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨hupper, hhalf⟩ := endpoint_upper_bounds hc hc1 hn
  have hnonneg := div_nonneg (Nat.cast_nonneg (α := ℚ) (maximumSize c n)) hnq.le
  refine le_min (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  have hfloor : ⌊c * n⌋₊ ≤ n := by
    simpa using Nat.floor_mono (mul_le_mul_of_nonneg_right hc1 hnq.le)
  have hchange := maximumSize_le_of_endpoint_change c 1 n
  rw [maximumSize_one n hn, one_mul, Nat.floor_natCast] at hchange
  have hcast : ((n / 2 : ℕ) : ℚ) ≤ maximumSize c n + (n - ⌊c * n⌋₊ : ℕ) := by
    exact_mod_cast hchange
  rw [Nat.cast_sub hfloor] at hcast
  have hround : (n : ℚ) ≤ 2 * ((n / 2 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hlower : c - 1 / 2 - (3 / 2) / n ≤ (maximumSize c n : ℚ) / n := by
    apply (le_div_iff₀ hnq).mpr
    rw [sub_mul, div_mul_cancel₀ _ hnq.ne', sub_mul]
    linarith [Nat.lt_floor_add_one (c * n)]
  have hr : (0 : ℚ) ≤ (3 / 2) / n := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Below one, parity-specific constructions remove the rounding loss on a
common tail. The error is half the distance to the nearer endpoint. -/
theorem eventually_normalized_error_le_endpoint {c : ℚ} (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - c / 2| ≤ min (c / 2) ((1 - c) / 2) := by
  have hgap : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - c))
  have hpos : 0 < N := by
    exact_mod_cast (div_pos (show (0 : ℚ) < 2 by decide) hgap).trans hN
  refine ⟨N, hpos, ?_⟩
  intro n hn
  have hnpos := hpos.trans_le hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hlarge : (2 : ℚ) ≤ n * (1 - c) :=
    (div_le_iff₀ hgap).mp (hN.le.trans (by exact_mod_cast hn))
  have hlower : c - 1 / 2 ≤ (maximumSize c n : ℚ) / n := by
    apply (le_div_iff₀ hnq).mpr
    rcases Nat.even_or_odd n with he | ho
    · exact lower_bound_even_endpoint hc1 hnpos he
    · nlinarith only [lower_bound_odd_endpoint hc ho, hlarge]
  have hhalf := (endpoint_upper_bounds hc hc1.le hnpos).2
  have hsmall := (normalized_error_le_endpoint_bound hc hc1.le hnpos).trans (min_le_left _ _)
  exact le_min hsmall (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The constant table `c/2` meets the prescribed tolerance when the distance
to either endpoint is at most `2ε`. Near zero it works for every positive n. -/
theorem gcd_table_approximation_of_endpoint (c ε : ℚ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 < ε) (h : c ≤ 2 * ε ∨ 1 - c ≤ 2 * ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  rcases h with h | h
  · refine ⟨1, 1, by decide, by decide, fun _ => c / 2, ?_⟩
    intro n hn
    exact (normalized_error_le_endpoint_bound hc hc1 hn).trans
      ((min_le_left _ _).trans (by linarith))
  · rcases hc1.lt_or_eq with hlt | rfl
    · obtain ⟨N, hN, hbound⟩ := eventually_normalized_error_le_endpoint hc hlt
      refine ⟨1, N, by decide, hN, fun _ => c / 2, ?_⟩
      intro n hn
      exact (hbound n hn).trans ((min_le_right _ _).trans (by linarith))
    · exact gcd_table_approximation_of_one_le 1 ε le_rfl hε

/-- On the full unit interval a constant entry attains error at most `1/6`
for every `n ≥ 3`, uniformly in the parameter. -/
theorem normalized_error_le_one_sixth {c : ℚ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 3 ≤ n) :
    |(maximumSize c n : ℚ) / n - (min c (1 / 2) - 1 / 6)| ≤ 1 / 6 := by
  have hnpos : 0 < n := by omega
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  obtain ⟨hcap, hhalf⟩ := endpoint_upper_bounds hc hc1 hnpos
  have hupper := le_min hcap hhalf
  have hlower := (le_div_iff₀ hnq).mpr (lower_bound_middle_third hc hn)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For tolerance at least `1/6`, a period-one table suffices for every
nonnegative rational parameter. -/
theorem gcd_table_approximation_of_one_sixth_le (c ε : ℚ) (hc : 0 ≤ c) (hε : 1 / 6 ≤ ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  rcases le_total c 1 with h | h
  · refine ⟨1, 3, by decide, by decide, fun _ => min c (1 / 2) - 1 / 6, ?_⟩
    intro n hn
    exact (normalized_error_le_one_sixth hc h hn).trans hε
  · exact gcd_table_approximation_of_one_le c ε h (lt_of_lt_of_le (by norm_num) hε)

end Erdos361
