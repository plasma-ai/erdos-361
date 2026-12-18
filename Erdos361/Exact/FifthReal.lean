module

public import Erdos361.Exact.FifthLower
public import Erdos361.Exact.OuterReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Real endpoints between one sixth and one fifth

The least-nondivisor formula applies outside the multiples of sixty.
For the five constructions on multiples of 420, the reflected integer
prefix ends one site below the complement of the upper cutoff.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Outside the multiples of sixty the least nondivisor is at most
six, so both endpoints are in the strict outer range. -/
theorem fifth_outer_exact {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n in atTop, ¬ 60 ∣ n →
      maximumSizeReal s n = outerValue s n ∧
      maximumSizeReal (1 - s) n = outerValue (1 - s) n := by
  have hs : 0 < s := by linarith
  have hs' : s < 1 := by linarith
  have ht : 0 < 1 - s := by linarith
  have ht' : 1 - s < 1 := by linarith
  filter_upwards [outer_real_exact hs hs', outer_real_exact ht ht',
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro h60
  have hq : leastNondivisor n ≤ 6 := by
    by_contra! h
    have h₃ : 3 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    have h₄ : 4 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    have h₅ : 5 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    omega
  have hb : (leastNondivisor n : ℝ) ≤ 6 := by exact_mod_cast hq
  have hprod : ((leastNondivisor n : ℝ) - 1) * s < 1 := by
    linarith [mul_le_mul_of_nonneg_right hb hs.le]
  constructor
  · apply hlow
    rw [outer_modulus_iff hs hs' hn, min_eq_left (by linarith : s ≤ 1 - s)]
    exact hprod
  · apply hhigh
    rw [outer_modulus_iff ht ht' hn, sub_sub_cancel, min_eq_right (by linarith : s ≤ 1 - s)]
    exact hprod

/-- The margins are uniform for both rounding conventions. -/
theorem fifth_real_room {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n : ℕ in atTop, 100000000 ≤ n ∧ ⌊(1 - s) * n⌋₊ < n ∧
      ∀ N : ℕ, N = ⌊s * n⌋₊ ∨ N = n - ⌊(1 - s) * n⌋₊ - 1 →
        n / 6 + 1000 ≤ N ∧ 5 * N + 1000 ≤ n := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (1002 : ℝ)
  filter_upwards [eventually_ge_atTop 100000000, h.eventually (gt_mem_nhds (sub_pos.mpr hl)),
    h.eventually (gt_mem_nhds (sub_pos.mpr hu))] with n hn h₁ h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hn'] at h₁ h₂
  have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' (by omega : n ≠ 0)).mpr
    (by simpa using mul_lt_mul_of_pos_right (by linarith : 1 - s < 1) hn')
  refine ⟨hn, hlt, ?_⟩
  intro N hN
  have hbound : |(N : ℝ) - s * n| ≤ 2 := by
    rcases hN with rfl | rfl
    · exact Shared.abs_floor_sub_le (by linarith) _
    · simpa only [sub_sub_cancel] using Shared.abs_reflectedCutoff_sub_le
        (by linarith : 0 ≤ 1 - s) (by linarith) n
  rw [abs_le] at hbound
  have hleft : n + 6000 ≤ 6 * N := by
    exact_mod_cast (show (n : ℝ) + 6000 ≤ 6 * N by linarith)
  exact ⟨by omega, by exact_mod_cast (show 5 * (N : ℝ) + 1000 ≤ n by linarith)⟩

/-- The full five-row maximum is attained or exceeded at both
real cutoffs on all sufficiently large multiples of 420. -/
theorem fifth_lower_real {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      fifthLow ⌊s * n⌋₊ n ≤ maximumSizeReal s n ∧
      fifthHigh (n - ⌊(1 - s) * n⌋₊ - 1) n ≤ maximumSizeReal (1 - s) n := by
  filter_upwards [fifth_real_room hl hu] with n hm
  intro hd
  obtain ⟨hn, hlt, hM⟩ := hm
  obtain ⟨hl₁, hu₁⟩ := hM _ (Or.inl rfl)
  obtain ⟨hl₂, hu₂⟩ := hM _ (Or.inr rfl)
  have hhigh := (fifth_lower hd hn hl₂ hu₂).2
  rw [show n - (n - ⌊(1 - s) * n⌋₊ - 1) - 1 = ⌊(1 - s) * n⌋₊ by omega] at hhigh
  exact ⟨(fifth_lower hd hn hl₁ hu₁).1, hhigh⟩

end Erdos361.Reciprocal
