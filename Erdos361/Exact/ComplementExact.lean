module

public import Erdos361.Exact.ComplementCritical
import Erdos361.Exact.OuterHigh
import Erdos361.Exact.OuterWitness
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# Exact values at every complementary reciprocal

An integer endpoint within one site of the reflected floor covers
both the strict and inclusive conventions. The outer range uses
the actual length n-M-1 of the prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The reflected prefix matters only when an integer through k fails
to divide the target. -/
noncomputable def complementValue (k n M : ℕ) : ℕ :=
  let q := leastNondivisor n
  let N := n - M - 1
  if q ≤ k then n / 2 - N + N / q
  else n / 2 - n / k + 1 + n / k / (k + 1) + complementBonus k n

private theorem complement_outer {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hqk : q ≤ k) :
    ∀ᶠ n in atTop, q = leastNondivisor n →
      ∀ M : ℕ, n - n / k - 1 ≤ M → M ≤ n - n / k →
        intervalMaximumSize M n = n / 2 - (n - M - 1) + (n - M - 1) / q := by
  have hk0 : 0 < k := by omega
  filter_upwards [outer_high hq (show 0 < 2 * k by omega), eventually_ge_atTop (3 * k)]
    with n hu hn
  intro heq M hlo hhi
  let N := n - M - 1
  have hD : 3 ≤ n / k := (Nat.le_div_iff_mul_le hk0).mpr hn
  have hsmall : 3 * (n / k) ≤ n := (Nat.mul_le_mul_right (n / k) hk).trans (Nat.mul_div_le n k)
  have hN : 2 * N + 1 ≤ n := by unfold N; omega
  have hlo' : n ≤ 2 * k * N := by
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact (Nat.lt_mul_div_succ n hk0).le.trans (Nat.mul_le_mul_left k (by unfold N; omega))
  have hhi' : (q - 1) * N + n / (2 * k) ≤ n := by
    have hdiv := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le n (2 * k)).trans hlo')
      (show 0 < 2 * k by omega)
    have hkn := Nat.mul_le_mul hqk (show N ≤ n / k by unfold N; omega)
    rw [Nat.sub_mul, Nat.one_mul]
    have := hkn.trans (Nat.mul_div_le n k)
    have := Nat.le_mul_of_pos_left N (show 0 < q by omega)
    omega
  have hnd : ¬ q ∣ n := heq.symm ▸ leastNondivisor_not_dvd (by omega : 0 < n)
  have h := le_antisymm (hu heq N hlo' hhi' hN) (outer_witness hnd hN)
  rwa [show n - N - 1 = M by unfold N; omega] at h

/-- The inclusive and strict integer cutoffs share one threshold for
each fixed order k. -/
theorem complement_exact {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, ∀ M : ℕ, n - n / k - 1 ≤ M → M ≤ n - n / k →
      intervalMaximumSize M n = complementValue k n M := by
  have ho : ∀ᶠ n in atTop, ∀ q ∈ Finset.Icc 2 k, q = leastNondivisor n →
      ∀ M : ℕ, n - n / k - 1 ≤ M → M ≤ n - n / k →
        intervalMaximumSize M n = n / 2 - (n - M - 1) + (n - M - 1) / q := by
    rw [eventually_all_finset]
    intro q hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hq
    exact complement_outer hk hlo hhi
  filter_upwards [ho, complement_critical hk] with n hout hcrit
  intro M hlo hhi
  unfold complementValue
  dsimp only
  split
  · rename_i hq
    exact hout _ (Finset.mem_Icc.mpr ⟨two_le_leastNondivisor n, hq⟩) rfl M hlo hhi
  · rename_i hq
    exact hcrit (by omega) M hlo hhi

/-- The catalog's inclusive real cutoff at 1 - 1 / k. -/
theorem maximumSizeReal_complement_exact (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n in atTop, maximumSizeReal (1 - 1 / (k : ℝ)) n =
      complementValue k n ⌊(1 - 1 / (k : ℝ)) * n⌋₊ := by
  filter_upwards [complement_exact hk] with n he
  let M := ⌊(1 - 1 / (k : ℝ)) * n⌋₊
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 ≤ (1 - 1 / (k : ℝ)) * n :=
    mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hk0).mpr (by simpa only [one_mul] using h1))) (Nat.cast_nonneg n)
  have hfloor : (M : ℝ) ≤ (1 - 1 / (k : ℝ)) * n := Nat.floor_le hp
  have hceil : (1 - 1 / (k : ℝ)) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hdiv' : (n : ℝ) / k < ((n / k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hk0, mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n (show 0 < k by omega)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul] at hfloor hceil
  have hlo : n < M + n / k + 2 := by
    exact_mod_cast (show (n : ℝ) < M + ((n / k : ℕ) : ℝ) + 2 by linarith)
  have hhi : M + n / k ≤ n := by
    exact_mod_cast (show (M : ℝ) + ((n / k : ℕ) : ℝ) ≤ n by linarith)
  exact he M (by omega) (by omega)

end Erdos361.Reciprocal
