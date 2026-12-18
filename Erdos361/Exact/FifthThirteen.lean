module

public import Erdos361.Exact.FifthThirteenDefs
public import Erdos361.Exact.FifthThirteenCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counts from the partition inequalities modulo thirteen

The excesses are signed. The class of multiples cannot contribute
a positive excess. For the reflected cutoff, count the partition
with parts five and seven twice to cover every label twice except six.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_thirteen_count {A : Finset ℕ} {M v K : ℕ} {b : ℤ}
    (hclass : ∀ x ∈ A, ∃ j : ℕ, j ≤ K ∧ x ≡ j * v [MOD 13])
    (hsum : ∑ j ∈ Finset.range (K + 1), fifthThirteenExcess A v M j ≤ b) :
    (A.card : ℤ) ≤ ((∑ j ∈ Finset.range (K + 1), (M - j * v) / 13 : ℕ) : ℤ) + b := by
  have hsub : A ⊆ (Finset.range (K + 1)).biUnion (fifthThirteenClass A v) := by
    intro x hx
    obtain ⟨j, hj, hmod⟩ := hclass x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx, hmod⟩⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle' : (A.card : ℤ) ≤ ∑ j ∈ Finset.range (K + 1),
      ((fifthThirteenClass A v j).card : ℤ) := by exact_mod_cast hle
  unfold fifthThirteenExcess at hsum
  rw [Finset.sum_sub_distrib] at hsum
  rw [Nat.cast_sum]
  omega

private theorem fifth_thirteen_zero {A : Finset ℕ} {M : ℕ} (v : ℕ)
    (hA : A ⊆ Finset.Icc 1 M) : fifthThirteenExcess A v M 0 ≤ 0 := by
  have hsub : fifthThirteenClass A v 0 ⊆ multiplesInInterval M 13 := by
    intro x hx
    obtain ⟨hxA, hx0⟩ := Finset.mem_filter.mp hx
    have hx13 : 13 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hx0)
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA hxA)
    exact Finset.mem_image.mpr ⟨x / 13, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.mul_div_cancel' hx13⟩
  have h := Finset.card_le_card hsub
  rw [multiplesInInterval_card M (by decide)] at h
  rw [fifthThirteenExcess, zero_mul, Nat.sub_zero]
  omega

/-- Four copies of each nonzero label bound the short-prefix gain by four. -/
theorem fifth_thirteen_upper {n N : ℕ} {A : Finset ℕ}
    (_hd : 420 ∣ n) (_hp : ¬ 13 ∣ n) (_hn : 100000000 ≤ n)
    (_hl : n / 6 + 1000 ≤ N) (_hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N)
    (hclass : ∀ x ∈ A, ∃ j : ℕ, j ≤ 2 ∧ x ≡ j * (n / 12) [MOD 13])
    (hpart : FifthThirteenPartsLow (fifthThirteenExcess A (n / 12) N)) :
    A.card ≤ N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13 + 4 := by
  have hzero := fifth_thirteen_zero (n / 12) hA
  have h := fifth_thirteen_count (M := N) (b := 4) hclass (by
    unfold FifthThirteenPartsLow at hpart
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
    omega)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add,
    zero_mul, one_mul, Nat.sub_zero] at h
  omega

/-- The seven inequalities bound the gain by five. Four sites of
that gain offset the missing boundaries in the strict count. -/
theorem fifth_thirteen_upper_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 13 ∣ n) (_hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1))
    (hclass : ∀ x ∈ A, ∃ j : ℕ, j ≤ 9 ∧ x ≡ j * (n / 12) [MOD 13])
    (hpart : FifthThirteenPartsHigh (fifthThirteenExcess A (n / 12) (n - N - 1))) :
    A.card ≤ n / 2 - N + (N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13) + 1 := by
  have hzero := fifth_thirteen_zero (n / 12) hA
  have h := fifth_thirteen_count (M := n - N - 1) (b := 5) hclass (by
    unfold FifthThirteenPartsHigh at hpart
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
    omega)
  norm_num only [Nat.reduceAdd] at h
  rw [← fifth_thirteen_reflection hd hp hl hu]
  omega

end Erdos361.Reciprocal
