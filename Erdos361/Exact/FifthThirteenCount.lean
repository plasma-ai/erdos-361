module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Reflection of the strict count modulo thirteen

Write n = 12U and M = n - N - 1. The remainders of M + jU
for j from zero through twelve form a complete residue system.
The quotients for j from one through three account for the three
classes of the short prefix.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Summing the thirteen remainders gives the rounding correction. -/
private theorem fifth_thirteen_quotients {U : ℕ} (hp : ¬ 13 ∣ U) (M : ℕ) :
    (∑ i ∈ Finset.range 13, (M + i * U) / 13) + 6 = M + 6 * U := by
  let f (i : ℕ) := (M + i * U) % 13
  have hstep (i j : ℕ) (hle : i ≤ j) (hj : j < 13) (he : f i = f j) : i = j := by
    have hdiv : 13 ∣ (j - i) * U := by
      rw [Nat.sub_mul]
      unfold f at he
      omega
    have := ((by decide : Nat.Prime 13).dvd_mul.mp hdiv).resolve_right hp
    omega
  have hinj : Set.InjOn f (Finset.range 13) := by
    intro i hi j hj he
    rcases le_total i j with h | h
    · exact hstep i j h (Finset.mem_range.mp hj) he
    · exact (hstep j i h (Finset.mem_range.mp hi) he.symm).symm
  have hsub : (Finset.range 13).image f ⊆ Finset.range 13 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
  have htotal : (∑ i ∈ Finset.range 13, i) = 78 := by decide
  have hrem : (∑ i ∈ Finset.range 13, f i) = 78 := by
    rw [← heq] at htotal
    rwa [Finset.sum_image hinj] at htotal
  have hsum : (∑ i ∈ Finset.range 13, (f i + 13 * ((M + i * U) / 13))) =
      ∑ i ∈ Finset.range 13, (M + i * U) :=
    Finset.sum_congr rfl fun i _ => Nat.mod_add_div _ _
  rw [Finset.sum_add_distrib, hrem, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, Finset.card_range, ← Finset.sum_mul, htotal] at hsum
  omega

/-- The reflected strict count is four short of the prefix count
plus one term from every pair above the prefix. -/
theorem fifth_thirteen_reflection {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 13 ∣ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) :
    (∑ j ∈ Finset.range 10, (n - N - 1 - j * (n / 12)) / 13) + 4 =
      n / 2 - N + (N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13) := by
  let U := n / 12
  let M := n - N - 1
  have hU : n = 12 * U := by omega
  have hM : M = n - N - 1 := rfl
  have hp' : ¬ 13 ∣ U := by omega
  have hsum := fifth_thirteen_quotients hp' M
  let f (j : ℕ) := (M + j * U) / 13
  let g (j : ℕ) := (M - j * U) / 13
  have hsmall (j : ℕ) (hj : j < 3) : f (j + 1) + (N - j * U) / 13 + 1 = U := by
    have := Nat.mul_le_mul_right U (show j ≤ 2 by omega)
    unfold f
    rw [Nat.succ_mul]
    omega
  have hlarge (j : ℕ) (hj : j ≤ 9) : f (13 - j) = g j + U := by
    have := Nat.mul_le_mul_right U hj
    unfold f g
    rw [Nat.sub_mul]
    omega
  change (∑ i ∈ Finset.range 13, f i) + 6 = M + 6 * U at hsum
  have h0 : f 0 = g 0 := by simp [f, g]
  have h1 := hsmall 0 (by decide)
  have h2 := hsmall 1 (by decide)
  have h3 := hsmall 2 (by decide)
  norm_num only [Nat.reduceAdd, zero_mul, one_mul, Nat.sub_zero] at h1 h2 h3
  change (∑ j ∈ Finset.range 10, g j) + 4 =
    n / 2 - N + (N / 13 + (N - U) / 13 + (N - 2 * U) / 13)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd] at hsum ⊢
  have htail (i : ℕ) (hi : 4 ≤ i) (hi' : i < 13) : f i = g (13 - i) + U := by
    simpa only [Nat.sub_sub_self hi'.le] using hlarge (13 - i) (by omega)
  simp only [htail 4 (by decide) (by decide), htail 5 (by decide) (by decide),
    htail 6 (by decide) (by decide), htail 7 (by decide) (by decide),
    htail 8 (by decide) (by decide), htail 9 (by decide) (by decide),
    htail 10 (by decide) (by decide), htail 11 (by decide) (by decide),
    htail 12 (by decide) (by decide), Nat.reduceSub] at hsum
  omega

end Erdos361.Reciprocal
