module

public import Erdos361.Reciprocal.Definitions
public import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separation at a reciprocal cutoff

For a deficit s, trim the dense interval below the average s / k.
The restricted-sum lemma then supplies k distinct summands.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- An interval with H missing terms represents every target far enough
from both ends of the range of k-term sums. -/
theorem exists_dense_interval_sum {A : Finset ℕ} {k u N H s : ℕ}
    (hk : 2 ≤ k) (hH : H = N - u - (A ∩ Finset.Ioc u N).card)
    (hlo : k * (u + H + k) ≤ s) (hhi : s + k * (k * (H + k)) ≤ k * N) :
    ∃ S ⊆ A ∩ Finset.Ioc u N, S.card = k ∧ ∑ x ∈ S, x = s := by
  let y := s / k
  let L := y - (H + k)
  have hk0 : 0 < k := by omega
  have hy : u + H + k ≤ y := (Nat.le_div_iff_mul_le hk0).mpr (by rwa [Nat.mul_comm])
  have hLy : L + (H + k) = y := Nat.sub_add_cancel (by omega)
  have hys : k * y ≤ s := Nat.mul_div_le s k
  have hsy : s < k * y + k := by
    have heq := Nat.mod_add_div s k
    have hmod := Nat.mod_lt s hk0
    unfold y
    omega
  have hN : y + k * (H + k) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hk0
    rw [Nat.mul_add]
    omega
  have huL : u ≤ L := by omega
  let C := A ∩ Finset.Ioc L N
  have hC : C ⊆ A ∩ Finset.Ioc u N := by
    intro x hx
    obtain ⟨ha, hmem⟩ := Finset.mem_inter.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
    exact Finset.mem_inter.mpr ⟨ha, Finset.mem_Ioc.mpr ⟨huL.trans_lt hl, hr⟩⟩
  have hpos : C ⊆ Finset.Icc 1 N := by
    intro x hx
    have := Finset.mem_Ioc.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hholes : N - C.card ≤ L + H := by
    have hsub : A ∩ Finset.Ioc u N ⊆ Finset.Ioc u L ∪ C := by
      intro x hx
      obtain ⟨ha, hmem⟩ := Finset.mem_inter.mp hx
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
      by_cases h : x ≤ L
      · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hl, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨ha, Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge h, hr⟩⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ioc] at hcard
    omega
  have hlower : k * (N - C.card) + k * (k + 1) / 2 ≤ s := by
    have htri : k * (k + 1) / 2 ≤ k * k := by
      have : k * (k + 1) ≤ k * (k + k) := Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_add k k k] at this
      omega
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left k hholes) htri)
    rw [← Nat.mul_add, Nat.add_assoc, hLy]
    exact hys
  have hupper (D : Finset ℕ) (hD : D ⊆ C) (hd : D.card = k - 1) :
      s ≤ N + ∑ x ∈ D, x := by
    have hsum : D.card * L ≤ ∑ x ∈ D, x := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun _ hx =>
        (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hD hx)).2).1.le
    have hmul : k * L = D.card * L + L := by rw [← Nat.succ_mul, show D.card.succ = k by omega]
    rw [← hLy, Nat.mul_add, hmul] at hsy
    omega
  obtain ⟨S, hS, hcard, hsum⟩ := exists_restricted_sum hpos hk (by omega) hlower hupper
  exact ⟨S, hS.trans hC, hcard, hsum⟩

/-- Near the interval alternative, a term of size at least B must be
strictly above t / (k + 1) - B. Otherwise k larger terms complete it. -/
theorem critical_no_intermediate {A : Finset ℕ} {k N t H B x : ℕ}
    (hk : 2 ≤ k) (ht : t = k * N) (ha : Avoids A t) (hx : x ∈ A)
    (hH : H = N - t / (k + 1) - (A ∩ Finset.Ioc (t / (k + 1)) N).card)
    (hB : B = k * (k * (H + k) + 2)) (hlo : B ≤ x) : t / (k + 1) < x + B := by
  by_contra! hhi
  have hdiv := Nat.mul_div_le t (k + 1)
  rw [Nat.succ_mul] at hdiv
  have hwidth : k * (k * (H + k)) ≤ B := hB ▸ Nat.mul_le_mul_left k (by omega)
  have hlower : k * (t / (k + 1) + H + k) ≤ t - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    have := Nat.le_mul_of_pos_left (k * (H + k)) (by omega : 0 < k)
    omega
  have hupper : t - x + k * (k * (H + k)) ≤ k * N := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hH hlower hupper
  have hxS : x ∉ S := by
    intro h
    have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS h)).2).1
    omega
  apply ha (insert x S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hx (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hxS, hsum]
  omega

end Erdos361.Reciprocal
