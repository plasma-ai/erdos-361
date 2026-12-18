module

public import Erdos361.UpperBound.LinearRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer upper bound on bands ten through 549 -/

@[expose] public section

namespace Erdos361

/-- The semigroup upper bound on all cutoffs from one five-hundred-fiftieth to one tenth. -/
def OuterBandsSemigroupUpper : Prop :=
  ∀ s : ℝ, 1 / 550 ≤ s → s ≤ 1 / 10 → SemigroupUpperAt s

/-- The semigroup upper bound on the closed reciprocal band of index k. -/
def SemigroupUpperOnBand (k : ℕ) : Prop :=
  ∀ s : ℝ, 1 / ((k : ℝ) + 1) ≤ s → s ≤ 1 / k → SemigroupUpperAt s

/-- The reciprocal bands of a consecutive range cover the closed interval between their
outer endpoints. The top index also covers the left endpoint of the interval. -/
theorem exists_band_of_bounded_cutoff {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : k₀ ≤ k₁)
    {s : ℝ} (hlo : 1 / ((k₁ : ℝ) + 1) ≤ s) (hhi : s ≤ 1 / k₀) :
    ∃ k : ℕ, k₀ ≤ k ∧ k ≤ k₁ ∧ 1 / ((k : ℝ) + 1) ≤ s ∧ s ≤ 1 / k := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlo
  have hk₀R : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hinv : (k₀ : ℝ) ≤ 1 / s := by
    rw [le_div_iff₀ hs, mul_comm, ← le_div_iff₀ hk₀R]
    exact hhi
  let k := min ⌊1 / s⌋₊ k₁
  have hk : k₀ ≤ k := le_min (Nat.le_floor hinv) hk₁
  refine ⟨k, hk, min_le_right .., ?_, ?_⟩
  · rcases le_total ⌊1 / s⌋₊ k₁ with h | h
    · rw [show k = ⌊1 / s⌋₊ from min_eq_left h, div_le_iff₀ (by positivity)]
      have h' := Nat.lt_floor_add_one (1 / s)
      rw [div_lt_iff₀ hs] at h'
      linarith
    · rwa [show k = k₁ from min_eq_right h]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkf : (k : ℝ) ≤ ⌊1 / s⌋₊ := by
      exact_mod_cast (min_le_left ⌊1 / s⌋₊ k₁)
    have h := hkf.trans (Nat.floor_le (by positivity : 0 ≤ 1 / s))
    rw [le_div_iff₀ hkR, mul_comm, ← le_div_iff₀ hs]
    exact h

/-- The band upper bound gives the same estimate for rational cutoffs and targets divisible
by six, in the form used by the low-cutoff reduction. -/
theorem rationalCutoffUpper_of_outerBandsSemigroupUpper (h : OuterBandsSemigroupUpper) :
    ∀ q : ℚ, 1 / 550 ≤ q → q ≤ 1 / 10 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hlo : (1 / 550 : ℝ) ≤ q := by
    simpa using (Rat.cast_le.mpr hq : ((1 / 550 : ℚ) : ℝ) ≤ (q : ℝ))
  have hhi : (q : ℝ) ≤ 1 / 10 := by
    simpa using (Rat.cast_le.mpr hq' : (q : ℝ) ≤ ((1 / 10 : ℚ) : ℝ))
  obtain ⟨N, hN⟩ := h q hlo hhi ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

end Erdos361
