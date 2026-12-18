module

public import Erdos361.Exact.OuterTableRows
import Erdos361.Reciprocal.Definitions
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Arithmetic conditions for the rows of an outer band -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem outer_rows_nonempty {k : ℕ} (hk : 6 ≤ k) {s : ℝ} {n : ℕ} (hn : 0 < n)
    (hd : OuterTarget k n) : (outerRows k s n).Nonempty := by
  rcases le_or_gt (bandJoin k) s with h | h
  · exact ⟨.active, mem_outerRows.mpr h⟩
  by_cases hdiv : k + 2 ∣ n
  · exact ⟨.plateau, mem_outerRows.mpr ⟨h.le, hdiv⟩⟩
  have he : leastNondivisor n = k + 2 := by
    have hq := two_le_leastNondivisor n
    apply le_antisymm
    · exact le_of_not_gt fun hlt => hdiv (dvd_of_lt_leastNondivisor (by omega) hlt)
    exact le_of_not_gt fun hlt => leastNondivisor_not_dvd hn (hd _ (by omega) (by omega))
  by_cases hp : (k + 2).Prime
  · have hu : k + 2 ≤ outerPrimeLimit k := by unfold outerPrimeLimit; split <;> omega
    exact ⟨.prime (k + 2), mem_outerRows.mpr ⟨hp, le_rfl, hu, hdiv⟩⟩
  exact ⟨.power (k + 2), mem_outerRows.mpr ⟨le_rfl, by omega, hp, he⟩⟩

theorem OuterTarget.even {k n : ℕ} (h : OuterTarget k n) (hk : 6 ≤ k) : 2 ∣ n :=
  h 2 (by decide) (by omega)

theorem OuterTarget.pair {k n : ℕ} (h : OuterTarget k n) (hd : k + 2 ∣ n) :
    (k + 1) * (k + 2) ∣ n :=
  (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (k + 1))).mul_dvd_of_dvd_of_dvd
    (h _ (by omega) le_rfl) hd

theorem outer_table_prime {k p : ℕ} {s : ℝ} (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s)
    (hu : s < 1 / (k : ℝ)) (hp : p.Prime) (hlo : k + 2 ≤ p) (hhi : p ≤ outerPrimeLimit k) :
    11 ≤ p ∧ 1 / ((p : ℝ) - 1) < s ∧ s < 2 / ((p : ℝ) - 1) ∧
      ∀ n : ℕ, OuterTarget k n → p - 1 ∣ 2 * n := by
  have h₁ : 11 ≤ p := by
    by_contra! hlt
    have h₈ : 8 ≤ p := by omega
    interval_cases p <;> revert hp <;> decide
  have h₂ : p ≤ 2 * k + 1 := by unfold outerPrimeLimit at hhi; split at hhi <;> omega
  have h₃ : (k : ℝ) + 2 ≤ p := by exact_mod_cast hlo
  have h₄ : (p : ℝ) ≤ 2 * k + 1 := by exact_mod_cast h₂
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨h₁, lt_of_le_of_lt ?_ hl, lt_of_lt_of_le hu ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ hk' (by linarith : 0 < (p : ℝ) - 1)]
    linarith
  intro n hd
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  rw [show p - 1 = 2 * j by omega]
  exact Nat.mul_dvd_mul_left _ (hd _ (by omega) (by omega))

end Erdos361.Reciprocal
