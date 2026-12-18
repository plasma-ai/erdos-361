module

public import Erdos361.DistinctTupleSum
public import Erdos361.FixedPair
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp

public section

namespace Erdos361

open Finset

/-- Each noninjective zero-sum tuple is counted by some pair of positions `i < j`.
There are `k.choose 2` choices of the pair and at most `|G|^(k-2)` tuples per choice. -/
theorem card_repeated_zeroSum_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin k → G))
    (hsum : ∀ x ∈ S, ∑ l, x l = 0) (hrep : ∀ x ∈ S, ¬ Function.Injective x) :
    S.card ≤ k.choose 2 * Fintype.card G ^ (k - 2) := by
  classical
  let pairs := ((univ : Finset (Fin k)) ×ˢ univ).filter (fun p => p.1 < p.2)
  let fiber (p : Fin k × Fin k) := (univ : Finset (Fin k → G)).filter
    (fun x => (∑ l, x l) = 0 ∧ x p.1 = x p.2)
  have hcard : pairs.card = k.choose 2 := by
    unfold pairs
    rw [card_product_filter_lt]
    simp
  have hsub : S ⊆ pairs.biUnion fiber := by
    intro x hx
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp (hrep x hx)
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨by simp, h⟩,
        mem_filter.mpr ⟨mem_univ _, hsum x hx, heq⟩⟩
    · exact mem_biUnion.mpr ⟨(j, i), mem_filter.mpr ⟨by simp, h⟩,
        mem_filter.mpr ⟨mem_univ _, hsum x hx, heq.symm⟩⟩
  calc
    S.card ≤ (pairs.biUnion fiber).card := card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (fiber p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, Fintype.card G ^ (k - 2) := sum_le_sum fun p hp =>
      card_zeroSum_fixedPair_le hk p.1 p.2 (mem_filter.mp hp).2.ne
    _ = k.choose 2 * Fintype.card G ^ (k - 2) := by simp [hcard]

/-- Tuples from an avoiding set whose representatives sum to `n` have a repeated
coordinate. Their residue classes sum to zero, so the finite group bound applies. -/
theorem card_tuples_of_avoids_le {n k : ℕ} [NeZero n] (hk : 3 ≤ k) {A : Finset ℕ}
    (hA : Avoids A n) (S : Finset (Fin k → ZMod n))
    (hmem : ∀ x ∈ S, ∀ i, (x i).val ∈ A) (hsum : ∀ x ∈ S, ∑ i, (x i).val = n) :
    S.card ≤ k.choose 2 * n ^ (k - 2) := by
  refine (card_repeated_zeroSum_le hk S ?_ ?_).trans_eq ?_
  · intro x hx
    simpa [Nat.cast_sum] using congrArg (fun t : ℕ => (t : ZMod n)) (hsum x hx)
  · intro x hx hxinj
    exact not_injective_of_avoids_of_sum_eq hA (hmem x hx) (hsum x hx)
      ((ZMod.val_injective n).comp hxinj)
  · rw [ZMod.card]

/-- Normalizing by the number of unrestricted zero-sum tuples gives the bound
`k.choose 2 / n` for any list of arcs whose solutions have ordinary sum `n`. -/
theorem normalized_tuple_count_of_avoids_le {n k : ℕ} [NeZero n] (hk : 3 ≤ k)
    {A : Finset ℕ} (hA : Avoids A n) (S : Finset (Fin k → ZMod n))
    (hmem : ∀ x ∈ S, ∀ i, (x i).val ∈ A) (hsum : ∀ x ∈ S, ∑ i, (x i).val = n) :
    (S.card : ℝ) / (n : ℝ) ^ (k - 1) ≤ (k.choose 2 : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcount : (S.card : ℝ) ≤ (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 2) := by
    exact_mod_cast card_tuples_of_avoids_le hk hA S hmem hsum
  calc
    (S.card : ℝ) / (n : ℝ) ^ (k - 1) ≤
        ((k.choose 2 : ℝ) * (n : ℝ) ^ (k - 2)) / (n : ℝ) ^ (k - 1) :=
      div_le_div_of_nonneg_right hcount (pow_nonneg hn.le _)
    _ = (k.choose 2 : ℝ) / n := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      field_simp

end Erdos361
