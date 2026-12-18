module

public import Erdos361.Exact.CriticalSeparation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation and the middle interval near a reciprocal cutoff

The positive part z of the gap between the target and k times
the endpoint shifts the lower endpoint of the excluded interval by z.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A member at least z + B must be strictly above u - B. Otherwise
the dense interval supplies its complement with k distinct terms. -/
theorem band_no_intermediate {A : Finset ℕ} {n k u N H B z x : ℕ}
    (hk : 2 ≤ k) (hn : (k + 1) * u ≤ n) (hz : n ≤ k * N + z)
    (ha : Avoids A n) (hx : x ∈ A)
    (hH : H = N - u - (A ∩ Finset.Ioc u N).card)
    (hB : B = k * (k * (H + k) + 2)) (hlo : z + B ≤ x) : u < x + B := by
  by_contra! hhi
  rw [Nat.succ_mul] at hn
  have hwidth : k * (k * (H + k)) ≤ B := hB ▸ Nat.mul_le_mul_left k (by omega)
  have hlower : k * (u + H + k) ≤ n - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    have := Nat.le_mul_of_pos_left (k * (H + k)) (by omega : 0 < k)
    omega
  have hupper : n - x + k * (k * (H + k)) ≤ k * N := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hH hlower hupper
  have hxS : x ∉ S := by
    intro h
    have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS h)).2).1
    omega
  apply ha (insert x S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hx (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hxS, hsum]
  omega

/-- The middle part has at most as many members as the upper
interval of the witness through v. -/
theorem band_middle_card_le {A C : Finset ℕ} {n k u N H B v z : ℕ}
    (hk : 2 ≤ k) (hn : n = (k + 1) * u) (hz : n ≤ k * N + z)
    (ha : Avoids A n) (hC : C ⊆ A) (hcv : C ⊆ Finset.Icc 1 v)
    (hH : H = N - u - (A ∩ Finset.Ioc u N).card)
    (hB : B = k * (k * (H + k) + 2)) (hv : v = u + k * B)
    (hlo : ∀ x ∈ C, z + B ≤ x) :
    C.card ≤ v - (u - (k + 1) / 2) := by
  by_contra! h
  have hsize := Finset.card_le_card hcv
  rw [Nat.card_Icc] at hsize
  have hBpos : 1 ≤ B := by rw [hB]; exact Nat.mul_pos (by omega) (by omega)
  have hkB : k ≤ k * B := by simpa using Nat.mul_le_mul_left k hBpos
  have hcard : k + 1 ≤ C.card := by omega
  have hlower : (k + 1) * (v - C.card) + (k + 1) * (k + 1 + 1) / 2 ≤ n := by
    have hd : v - C.card + 1 + (k + 1) / 2 ≤ u := by omega
    have hm := Nat.mul_le_mul_left (k + 1) hd
    have hceil := Nat.mul_le_mul_left (k + 1) (show k ≤ 2 * ((k + 1) / 2) by omega)
    have htri : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.mul_add, Nat.mul_succ] at hm
    rw [Nat.mul_left_comm] at hceil
    omega
  have hupper (S : Finset ℕ) (hS : S ⊆ C) (hc : S.card = k + 1 - 1) :
      n ≤ v + ∑ x ∈ S, x := by
    have hsum : (∑ _x ∈ S, u) ≤ ∑ x ∈ S, (x + B) :=
      Finset.sum_le_sum (fun x hx =>
        (band_no_intermediate hk hn.ge hz ha (hC (hS hx)) hH hB (hlo x (hS hx))).le)
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      smul_eq_mul, show S.card = k by omega] at hsum
    rw [Nat.succ_mul] at hn
    omega
  obtain ⟨S, hS, _, hsum⟩ := exists_restricted_sum hcv (by omega) hcard hlower hupper
  exact ha S (Finset.mem_powerset.mpr (hS.trans hC)) hsum

end Erdos361.Reciprocal
