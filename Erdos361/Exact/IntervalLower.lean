module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two intervals at an integer cutoff

The construction is the reciprocal case of §2 of
[Davis's proof](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md#2-constructions).
The witness uses the same upper endpoint for both conventions. These
theorems prove the lower bound only.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Twice the smallest possible sum of distinct terms above D. -/
private theorem high_sum_lower (S : Finset ℕ) (D : ℕ) (h : ∀ x ∈ S, D < x) :
    S.card * (2 * D + S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_min generalizing D with
  | empty => simp
  | insert a S hmin ih =>
    have ha : a ∉ S := fun ha => (Nat.lt_irrefl a) (hmin a ha)
    have hD := h a (Finset.mem_insert_self a S)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith [ih a hmin, Nat.mul_le_mul_left S.card hD]

/-- Twice the largest possible sum of distinct terms below B. -/
private theorem high_sum_upper (S : Finset ℕ) (B : ℕ) (h : ∀ x ∈ S, x < B) :
    2 * (∑ x ∈ S, x) + S.card * (S.card + 1) ≤ 2 * B * S.card := by
  induction S using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (Nat.lt_irrefl a) (hmax a ha)
    have hB := h a (Finset.mem_insert_self a S)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith [ih a hmax, Nat.mul_le_mul_left S.card hB]

private theorem high_sum_upper_k (S : Finset ℕ) (B k : ℕ) (h : ∀ x ∈ S, x < B)
    (hcard : S.card ≤ k) (hkB : k < B) :
    2 * (∑ x ∈ S, x) + k * (k + 1) ≤ 2 * B * k := by
  have hsum := high_sum_upper S B h
  have hmul : 0 ≤ ((k : ℤ) - S.card) * (2 * B - (k : ℤ) - S.card - 1) :=
    mul_nonneg (by omega) (by omega)
  zify at hsum ⊢
  nlinarith only [hsum, hmul]

/-- The integer just below the upper interval in Davis's Theorem 1. -/
def intervalFloor (k n : ℕ) : ℕ :=
  (n - k * (k + 1) / 2) / (k + 1)

/-- The same witness works at both endpoints when the target is k * B. -/
def intervalWitness (k B : ℕ) : Finset ℕ :=
  Finset.Icc 1 (k - 1) ∪ Finset.Icc (intervalFloor k (k * B) + 1) (B - 1)

/-- At most k large terms leave room for all small terms. Any k + 1 large
terms already exceed the target. -/
theorem intervalWitness_avoids {k B : ℕ} (hk : 2 ≤ k) (hkB : k < B) :
    Avoids (intervalWitness k B) (k * B) := by
  let D := intervalFloor k (k * B)
  intro S hS hsum
  let L := S.filter (fun x => x < k)
  let H := S.filter (fun x => ¬ x < k)
  have hsplit : (∑ x ∈ L, x) + (∑ x ∈ H, x) = k * B :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => x < k) (fun x => x)).trans hsum
  have hb (x : ℕ) (hx : x ∈ H) : D < x ∧ x < B := by
    obtain ⟨hmem, hlarge⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp hS hmem) with hlo | hhi
    · have := Finset.mem_Icc.mp hlo
      omega
    · have : D + 1 ≤ x ∧ x ≤ B - 1 := Finset.mem_Icc.mp hhi
      omega
  by_cases hcard : H.card ≤ k
  · have hlow : L ⊆ Finset.range k := fun _ hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hlow
    have htri : (∑ x ∈ Finset.range k, x) * 2 + k = k * k := by
      rw [Finset.sum_range_id_mul_two]
      nlinarith only [congrArg (k * ·) (show k - 1 + 1 = k by omega)]
    have htop := high_sum_upper_k H B k (fun x hx => (hb x hx).2) hcard hkB
    nlinarith only [hle, htri, htop, hsplit, hk]
  · have hmul : k * B - k * (k + 1) / 2 < (k + 1) * (D + 1) :=
      Nat.lt_mul_div_succ _ (Nat.succ_pos k)
    have hdiv : 2 * (k * B) ≤ 2 * (k * B - k * (k + 1) / 2) + k * (k + 1) := by
      omega
    have hstep : (k + 1) * (2 * D + (k + 1) + 1) ≤ H.card * (2 * D + H.card + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbot := hstep.trans (high_sum_lower H D (fun x hx => (hb x hx).1))
    nlinarith only [hbot, hmul, hdiv, hsplit, Nat.zero_le (∑ x ∈ L, x)]

theorem intervalWitness_card {k B : ℕ} (hk : 2 ≤ k) (hB : 2 * (k + 1) ≤ B) :
    (intervalWitness k B).card = B - intervalFloor k (k * B) + k - 2 := by
  have hmin : k ≤ intervalFloor k (k * B) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    change k * (k + 1) ≤ k * B - k * (k + 1) / 2
    have hmul : 2 * (k * (k + 1)) ≤ k * B := by
      nlinarith only [Nat.mul_le_mul_left k hB]
    omega
  have hmax : intervalFloor k (k * B) < B := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr
    exact (Nat.sub_le _ _).trans_lt (by nlinarith)
  have hd : Disjoint (Finset.Icc 1 (k - 1))
      (Finset.Icc (intervalFloor k (k * B) + 1) (B - 1)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have := (Finset.mem_Icc.mp hx).2
    have := (Finset.mem_Icc.mp hy).1
    omega
  rw [intervalWitness, Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Icc]
  omega

/-- For a target divisible by k the two intervals attain Davis's proposed
size as a lower bound for both the strict and inclusive maxima. -/
theorem interval_lower_both {k B : ℕ} (hk : 2 ≤ k) (hB : 2 * (k + 1) ≤ B) :
    B - intervalFloor k (k * B) + k - 2 ≤ strictMaximumSize k (k * B) ∧
      B - intervalFloor k (k * B) + k - 2 ≤ maximumSize (1 / (k : ℚ)) (k * B) := by
  have hsub : intervalWitness k B ⊆ Finset.Icc 1 ((k * B - 1) / k) := by
    intro x hx
    have hb : 0 < x ∧ x < B := by
      rcases Finset.mem_union.mp hx with h | h
      · have := Finset.mem_Icc.mp h
        omega
      · have := Finset.mem_Icc.mp h
        omega
    exact (mem_strictInterval (by omega : 0 < k)).mpr
      ⟨hb.1, by rw [Nat.mul_comm k B]; exact Nat.mul_lt_mul_of_pos_right hb.2 (by omega)⟩
  have hstrict := le_intervalMaximumSize hsub (intervalWitness_avoids hk (by omega))
  rw [intervalWitness_card hk hB, ← strictMaximumSize_eq_intervalMaximumSize] at hstrict
  exact ⟨hstrict, hstrict.trans (strictMaximumSize_le_maximumSize k (k * B))⟩

/-- The lower bound in the branch where all integers through k divide n. -/
theorem interval_lower_of_lt_leastNondivisor {k n : ℕ} (hk : 2 ≤ k)
    (hq : k < leastNondivisor n) (hn : 2 * k * (k + 1) ≤ n) :
    n / k - intervalFloor k n + k - 2 ≤ strictMaximumSize k n ∧
      n / k - intervalFloor k n + k - 2 ≤ maximumSize (1 / (k : ℚ)) n := by
  have hk0 : 0 < k := by omega
  obtain ⟨B, rfl⟩ := dvd_of_lt_leastNondivisor hk0 hq
  have hB : 2 * (k + 1) ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ hk0
    nlinarith only [hn]
  rw [Nat.mul_div_cancel_left B hk0]
  exact interval_lower_both hk hB


end Erdos361.Reciprocal
