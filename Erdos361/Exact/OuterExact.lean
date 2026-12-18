module

public import Erdos361.Exact.OuterCompletion
public import Mathlib.Analysis.SpecificLimits.Basic
import Erdos361.Exact.OuterWitness
import Erdos361.Exact.OuterHigh
import Mathlib.Tactic.Linarith

/-!
# Exact values in the two outer ranges

A single positive integer k supplies both margins for the lower cutoff.
Above one half, apply the same bounds to the complementary prefix.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Keep a positive margin at zero and at the least-nondivisor boundary. -/
private theorem outer_margin {q : ℕ} {M : ℕ → ℕ} {c : ℝ}
    (hq : 2 ≤ q) (hc : 0 < c) (hcq : ((q : ℝ) - 1) * c < 1)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, n ≤ k * M n ∧ (q - 1) * M n + n / k ≤ n := by
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨k, hk, hlo, hhi⟩ := ((eventually_gt_atTop 0).and
    ((hone.eventually (gt_mem_nhds hc)).and
      (hone.eventually (gt_mem_nhds (sub_pos.mpr hcq))))).exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlim := hM.const_mul ((q : ℝ) - 1)
  have hsep : ((q : ℝ) - 1) * c < 1 - 1 / k := by linarith
  refine ⟨k, hk, ?_⟩
  filter_upwards [hM.eventually (lt_mem_nhds hlo), hlim.eventually (gt_mem_nhds hsep),
    eventually_gt_atTop 0] with n hl hh hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have := (div_lt_div_iff₀ hk' hn').mp hl
    exact_mod_cast (show (n : ℝ) ≤ k * (M n : ℝ) by linarith)
  · rw [← mul_div_assoc, div_lt_iff₀ hn'] at hh
    have hdiv := Nat.cast_div_le (α := ℝ) (m := n) (n := k)
    have h : (((q - 1 : ℕ) : ℝ) * (M n : ℝ)) + ((n / k : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
      rw [sub_mul (1 : ℝ), div_mul_eq_mul_div, one_mul] at hh
      linarith
    exact_mod_cast h

/-- For fixed q, the lower range includes every positive limiting ratio
strictly below 1 / (q - 1). -/
theorem outer_left {q : ℕ} {M : ℕ → ℕ} {c : ℝ}
    (hq : 2 ≤ q) (hc : 0 < c) (hcq : ((q : ℝ) - 1) * c < 1)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, q = leastNondivisor n → intervalMaximumSize (M n) n = M n / q + q - 2 := by
  obtain ⟨k, hk, hm⟩ := outer_margin hq hc hcq hM
  filter_upwards [hm, outer_lower_exact hq hk] with n hn he
  exact fun h => he h _ hn.1 hn.2

/-- Reflecting the integer cutoff preserves the limiting ratio after
replacing c by 1 - c. -/
private theorem outer_reflect {M : ℕ → ℕ} {c : ℝ} (hc : c < 1)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => ((n - M n - 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 - c)) := by
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hM).sub hone
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hM.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n hm hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : M n < n := by exact_mod_cast (div_lt_one hn').mp hm
  simp only [Nat.cast_sub hmn.le, Nat.cast_sub (show 1 ≤ n - M n by omega),
    Nat.cast_one, sub_div, div_self hn'.ne']

/-- Above one half the exact value depends on the reflected cutoff,
including the subtraction of one at integral endpoints. -/
theorem outer_right {q : ℕ} {M : ℕ → ℕ} {c : ℝ}
    (hq : 2 ≤ q) (hc : 1 / 2 < c) (hch : c < 1)
    (hcq : ((q : ℝ) - 1) * (1 - c) < 1)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, q = leastNondivisor n →
      intervalMaximumSize (M n) n = n / 2 - (n - M n - 1) + (n - M n - 1) / q := by
  obtain ⟨k, hk, hm⟩ := outer_margin hq (sub_pos.mpr hch) hcq (outer_reflect hch hM)
  filter_upwards [hm, outer_high hq hk, hM.eventually (gt_mem_nhds hch),
    hM.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with n hmargin he hu hl hn
  intro heq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : M n < n := by exact_mod_cast (div_lt_one hn').mp hu
  have hnm : n < 2 * M n := by
    exact_mod_cast (show (n : ℝ) < 2 * (M n : ℝ) by linarith [(lt_div_iff₀ hn').mp hl])
  have hN : 2 * (n - M n - 1) + 1 ≤ n := by omega
  have hnd : ¬ q ∣ n := heq.symm ▸ leastNondivisor_not_dvd hn
  have h := le_antisymm (he heq _ hmargin.1 hmargin.2 hN) (outer_witness hnd hN)
  rwa [show n - (n - M n - 1) - 1 = M n by omega] at h

end Erdos361.Reciprocal
