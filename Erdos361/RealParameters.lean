module

public import Erdos361.LargeParameter
public import Erdos361.ParameterBounds
public import Erdos361.Statement
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos361

/-- Rational parameters give the extremum used in the rational table theorem. -/
@[simp] theorem maximumSizeReal_ratCast (c : ℚ) (n : ℕ) :
    maximumSizeReal (c : ℝ) n = maximumSize c n := by
  have hcast : (c : ℝ) * n = ((c * n : ℚ) : ℝ) := by push_cast; rfl
  simp only [maximumSizeReal, maximumSize, hcast, ← Int.floor_toNat, Rat.floor_cast]

/-- At each positive `n`, the rational parameter `⌊cn⌋/n` gives the same endpoint. -/
private theorem floor_of_rational_cutoff (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ⌊(⌊c * n⌋₊ : ℚ) / n * n⌋₊ = ⌊c * n⌋₊ := by
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Nat.floor_natCast]

/-- The exact upper-range formula holds for every real `c ≥ 1`. -/
theorem maximumSizeReal_eq_of_one_le_proved {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    maximumSizeReal c n = ⌊c * n⌋₊ - (n + 1) / 2 := by
  let q : ℚ := ⌊c * n⌋₊ / n
  have hfloor : n ≤ ⌊c * n⌋₊ := Nat.le_floor (by
    simpa using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))
  have hq : 1 ≤ q := (le_div_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)).mpr (by
    simpa using (Nat.cast_le.mpr hfloor : (n : ℚ) ≤ ⌊c * n⌋₊))
  simpa only [maximumSizeReal, maximumSize, q, floor_of_rational_cutoff c hn.ne'] using
    maximumSize_eq_of_one_le hq hn

/-- The exact finite endpoint-change bound transfers to real parameters. -/
theorem maximumSizeReal_le_of_endpoint_change (c d : ℝ) (n : ℕ) :
    maximumSizeReal d n ≤ maximumSizeReal c n + (⌊d * n⌋₊ - ⌊c * n⌋₊) := by
  by_cases hn : n = 0
  · simp [hn, maximumSizeReal]
  · have h := maximumSize_le_of_endpoint_change ((⌊c * n⌋₊ : ℚ) / n) ((⌊d * n⌋₊ : ℚ) / n) n
    simpa only [maximumSize, maximumSizeReal, floor_of_rational_cutoff _ hn] using h

/-- The normalized sensitivity estimate follows by dividing this bound by `n`.
The additive unit allows the interval endpoints to have different fractional parts. -/
theorem abs_maximumSizeReal_sub_le {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    |(maximumSizeReal c n : ℝ) - maximumSizeReal d n| ≤ |c - d| * n + 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have bound (a b : ℝ) (ha : 0 ≤ a) :
      (maximumSizeReal a n : ℝ) - maximumSizeReal b n ≤ |a - b| * n + 1 := by
    have hchange := maximumSizeReal_le_of_endpoint_change b a n
    by_cases h : a ≤ b
    · have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right h hn)
      simp only [Nat.sub_eq_zero_of_le hfloor, Nat.add_zero] at hchange
      have hreal : (maximumSizeReal a n : ℝ) ≤ maximumSizeReal b n := by exact_mod_cast hchange
      linarith [mul_nonneg (abs_nonneg (a - b)) hn]
    · have hba := le_of_not_ge h
      have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right hba hn)
      have hreal : (maximumSizeReal a n : ℝ) ≤ maximumSizeReal b n + (⌊a * n⌋₊ - ⌊b * n⌋₊ : ℕ) := by
        exact_mod_cast hchange
      rw [Nat.cast_sub hfloor] at hreal
      rw [abs_of_nonneg (sub_nonneg.mpr hba), sub_mul]
      linarith [Nat.floor_le (mul_nonneg ha hn), Nat.lt_floor_add_one (b * n)]
  have hrev := bound d c hd
  rw [abs_sub_comm d c] at hrev
  exact abs_le.mpr ⟨by linarith, bound c d hc⟩

private theorem real_table_of_rational_parameters_above (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hrat : ∀ (q δ : ℚ), c < (q : ℝ) → 0 < δ →
      ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
        |(maximumSize q n : ℚ) / n - table (n.gcd Q)| ≤ δ) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - table (n.gcd Q)| ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨q, hcq, hqc⟩ := exists_rat_btwn (show c < c + (δ : ℝ) by linarith)
  obtain ⟨Q, N, hQ, hN, table, htable⟩ := hrat q δ hcq (by exact_mod_cast hδ)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (δ : ℝ))
  refine ⟨Q, max N K, hQ, hN.trans_le (le_max_left ..), table, ?_⟩
  intro n hn
  have hnN := (le_max_left ..).trans hn
  have hnK := (le_max_right ..).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hnN
  have hone : 1 ≤ (δ : ℝ) * n := by
    have h := hK.le.trans (show (K : ℝ) ≤ n by exact_mod_cast hnK)
    simpa [mul_comm] using (div_le_iff₀ hδ).mp h
  have hclose : |c - (q : ℝ)| ≤ δ := by rw [abs_of_nonpos (sub_nonpos.mpr hcq.le)]; linarith
  have hdiff := abs_maximumSizeReal_sub_le hc.le (hc.trans hcq).le n
  rw [maximumSizeReal_ratCast q n] at hdiff
  have hnorm : |(maximumSizeReal c n : ℝ) / n - (maximumSize q n : ℝ) / n| ≤ 2 * δ := by
    rw [← sub_div, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
    linarith [mul_le_mul_of_nonneg_right hclose hnpos.le]
  have htab : |(maximumSize q n : ℝ) / n - (table (n.gcd Q) : ℝ)| ≤ (δ : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (htable n hnN)
  exact (abs_sub_le _ ((maximumSize q n : ℝ) / n) _).trans (by linarith)

/-- The full rational table theorem implies the result for every positive real
parameter and positive real error tolerance. Entries of the table stay rational. -/
theorem real_gcd_table_approximation_of_rat
    (hrat : ∀ (q δ : ℚ), 0 < q → 0 < δ →
      ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
        |(maximumSize q n : ℚ) / n - table (n.gcd Q)| ≤ δ)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - table (n.gcd Q)| ≤ ε := by
  apply real_table_of_rational_parameters_above c ε hc hε
  intro q δ hq
  exact hrat q δ (by exact_mod_cast hc.trans hq)

/-- Above the unit cutoff, the proved rational result supplies a rational table
for every positive real tolerance, including at irrational parameters. -/
theorem real_gcd_table_approximation_of_one_le (c ε : ℝ) (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - table (n.gcd Q)| ≤ ε := by
  apply real_table_of_rational_parameters_above c ε (zero_lt_one.trans_le hc) hε
  intro q δ hq
  exact gcd_table_approximation_of_one_le q δ (by exact_mod_cast hc.trans hq.le)

end Erdos361
