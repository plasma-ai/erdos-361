module

public import Erdos361.Exact.FourthSevenTail
import Erdos361.Exact.SevenJoinWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The interval from 37/150 through one quarter

The two rounded endpoints at 37/150 can differ by one. Starting
from the lesser one, the interval wins both comparisons throughout
the transition window. The tail estimate covers every larger endpoint
through one quarter.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A single threshold covers all integer cutoffs from the reflected
prefix at 37/150 through one quarter, inclusive. -/
theorem fourth_seven_interval :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ∀ N : ℕ, 37 * n ≤ 150 * (N + 1) → 4 * N ≤ n →
      intervalMaximumSize N n = N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - n / 5 + 1 := by
  obtain ⟨δ, hδ, hwin⟩ := seven_join_window
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hwin, fourth_seven_tail hδ, hone.eventually (gt_mem_nhds hδ),
    eventually_ge_atTop 1000] with n hw ht he hn
  intro hd N hl hu
  rcases le_or_gt (N : ℝ) ((37 / 150 + δ) * n) with h | h
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlow : (37 / 150 - δ) * n ≤ (N : ℝ) := by
      have hl' : 37 * (n : ℝ) ≤ 150 * (N + 1 : ℝ) := by exact_mod_cast hl
      linarith [(div_lt_iff₀ hn').mp he]
    have hboth := hw N hlow h hd
    by_cases h7 : 7 ∣ n
    · simpa only [ite_eq_left h7] using hboth
    have hR : sevenCount N n ≤ N - n / 5 := by
      unfold sevenCount
      omega
    have hL : 1 ≤ triangularInverse (n - 4 * N + 5) := by
      by_contra! hl
      have hh := (triangularInverse_spec (n - 4 * N + 5)).2
      rw [show triangularInverse (n - 4 * N + 5) = 0 by omega] at hh
      omega
    simp only [ite_eq_right h7] at hboth
    omega
  · exact ht hd N h hu

end Erdos361.Reciprocal
