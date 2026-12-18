module

public import Erdos361.Exact.OuterPrimeFinite
public import Erdos361.Exact.OuterPrimeLower
public import Erdos361.Exact.OuterPrimeLowerHigh
public import Erdos361.Exact.OuterPrimeMargin

/-! # Exact local counts on the one-class prime ramps -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The two prime-ramp rows are attained for every sufficiently large
eligible target. The correction records whether n/(p-1) is half-integral. -/
theorem outer_prime_lower {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {s : ℝ} (hl : 1 / ((p : ℝ) - 1) < s) (hu : s < 2 / ((p : ℝ) - 1))
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 2 ∣ n → ¬ p ∣ n → p - 1 ∣ 2 * n →
      outerPrimeLow p (M n) n ≤ intervalMaximumSize (M n) n ∧
      outerPrimeHigh p (M n) n ≤ intervalMaximumSize (n - M n - 1) n := by
  obtain ⟨_, _, hm⟩ := OuterPrime.margin hp hp11 hl hu hM
  filter_upwards [hm] with n h
  intro heven hnd hd
  obtain ⟨_, _, _, D, _⟩ := h heven hnd hd
  exact ⟨OuterPrime.lower D, OuterPrime.lower_high D⟩

/-- The corresponding upper bounds require only that the prefix
miss a sufficiently small fraction of the target in multiples of p. -/
theorem outer_prime_upper {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {s : ℝ} (hl : 1 / ((p : ℝ) - 1) < s) (hu : s < 2 / ((p : ℝ) - 1))
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∃ K : ℕ, ∀ᶠ n in atTop, 2 ∣ n → ¬ p ∣ n → p - 1 ∣ 2 * n →
      ∀ A : Finset ℕ, Avoids A n → K * ((multiplesInInterval (M n) p \ A).card + 1) ≤ n →
        (A ⊆ Finset.Icc 1 (M n) → A.card ≤ outerPrimeLow p (M n) n) ∧
        (A ⊆ Finset.Icc 1 (n - M n - 1) → A.card ≤ outerPrimeHigh p (M n) n) := by
  obtain ⟨k, hk, hm⟩ := OuterPrime.margin hp hp11 hl hu hM
  refine ⟨k * p * p * (4 * p + 3), ?_⟩
  filter_upwards [hm] with n h
  intro heven hnd hd A ha hh
  obtain ⟨_, _, _, D, H⟩ := h heven hnd hd
  exact OuterPrime.finite D H hk ha hh

end Erdos361.Reciprocal
