module

public import Erdos361.UpperBound.LinearRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer upper bound on cutoffs at most `1 / 550`

Every cutoff `s` in `(0, 1 / 550]` lies on the reciprocal band `1 / (k + 1) ≤ s ≤ 1 / k` of an
index `k ≥ 550`. The outer bound at these cutoffs gives the rational upper bound for targets
divisible by six on the same range. -/

@[expose] public section

namespace Erdos361

/-- The upper bound for submonoids omitting the target at every cutoff in `(0, 1 / 550]`. -/
def OuterSemigroupUpper : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 550 → SemigroupUpperAt s

/-- The outer bound gives the rational upper bound for targets divisible by six at every
cutoff in `(0, 1 / 550]`. -/
theorem rationalCutoffUpper_of_outerSemigroupUpper (h : OuterSemigroupUpper) :
    ∀ q : ℚ, 0 < q → q ≤ 1 / 550 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n →
      ∀ S : AddSubmonoid ℕ, n ∉ S →
        (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε) := by
  intro q hq hq' ε hε
  have hqR : (q : ℝ) ≤ 1 / 550 := by
    have hcast : ((q : ℚ) : ℝ) ≤ ((1 / 550 : ℚ) : ℝ) := Rat.cast_le.mpr hq'
    simpa using hcast
  obtain ⟨N, hN⟩ := h q (by exact_mod_cast hq) hqR ε hε
  exact ⟨N, fun n hn _ S hS => hN n hn S hS⟩

/-- Every cutoff in `(0, 1 / 550]` lies on the band of the index `⌊1 / s⌋ ≥ 550`. -/
theorem exists_band {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 550) :
    ∃ k : ℕ, 550 ≤ k ∧ 1 / ((k : ℝ) + 1) ≤ s ∧ s ≤ 1 / k := by
  have hinv : (550 : ℝ) ≤ 1 / s := by
    rw [le_div_iff₀ hs]
    linarith
  refine ⟨⌊1 / s⌋₊, Nat.le_floor (by exact_mod_cast hinv), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h := Nat.lt_floor_add_one (1 / s)
    rw [div_lt_iff₀ hs] at h
    linarith
  · have hk : (0 : ℝ) < ⌊1 / s⌋₊ := by
      have : 550 ≤ ⌊1 / s⌋₊ := Nat.le_floor (by exact_mod_cast hinv)
      exact_mod_cast (show 0 < ⌊1 / s⌋₊ by omega)
    rw [le_div_iff₀ hk]
    have h := Nat.floor_le (show 0 ≤ 1 / s by positivity)
    rw [le_div_iff₀ hs] at h
    linarith

end Erdos361
