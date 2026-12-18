module

public import Erdos361.Exact.OuterOddDense
import all Erdos361.Exact.Prefix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Bounding the even terms near a dense odd progression -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- If there are too many even terms, their first sum reaching
three band widths leaves a deficit filled by k odd terms. -/
theorem outer_odd_even {k n U D N T : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hN : N + 1 = U + 2 * D) (ha : Avoids A n) (hT : 1000 * (k + 2) * T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card +
      k + 2)) ≤ T)
    (he : ∀ x ∈ A, x ≤ N → x % 2 = 0 → x ≤ 2 * D + T) :
    ((A ∩ Icc 1 N).filter (fun x => x % 2 = 0)).card ≤ D / 100 := by
  let E := (A ∩ Icc 1 N).filter (fun x => x % 2 = 0)
  change E.card ≤ D / 100
  by_contra! h
  have ht : 10 * (k + 2) ≤ T :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))).trans hH
  have hD : 8000 * T ≤ D :=
    (Nat.mul_le_mul_right T (show 8000 ≤ 1000 * (k + 2) by omega)).trans hT
  have hE : E ⊆ Icc 1 (2 * D + T) := by
    intro x hx
    obtain ⟨hx, hx₂⟩ := mem_filter.mp hx
    obtain ⟨hx, hxi⟩ := mem_inter.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hxi
    exact mem_Icc.mpr ⟨h₁, he x hx h₂ hx₂⟩
  have hsum := triangular_le_sum (E := E) (fun _ hx => (mem_Icc.mp (hE hx)).1)
  have hmul := Nat.mul_le_mul_left E.card (show 600 ≤ E.card + 1 by omega)
  obtain ⟨S, hS, hl, hr⟩ := exists_crossing_sum hE (show 0 < 3 * D by omega) (by omega)
  let z := ∑ x ∈ S, x
  change 3 * D ≤ z at hl
  change z ≤ _ at hr
  have hz : 2 ∣ z := Finset.dvd_sum (fun x hx =>
    Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp (hS hx)).2)
  have hn₂ : 2 ∣ n := hn.symm ▸ dvd_mul_of_dvd_left (dvd_add hke (dvd_refl 2)) U
  have hbase : n = k * U + 2 * U := by rw [hn, Nat.add_mul]
  have htop : n = k * N + k + 2 * D := by
    calc
      n = k * (U + 2 * D) + 2 * D := by rw [hn, hu]; ring
      _ = k * N + k + 2 * D := by rw [← hN, Nat.mul_add, Nat.mul_one]
  have hU : 7 * D ≤ U := by rw [hu]; exact Nat.mul_le_mul_right D (by omega)
  obtain ⟨B, hB, _, hb⟩ := outer_odd_dense (j := k) (y := n - z) hH
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd : Disjoint B S := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := (mem_filter.mp (mem_inter.mp (hB hx)).2).2
    have := (mem_filter.mp (hS hy)).2
    omega
  have hsub : E ⊆ A := (filter_subset _ _).trans inter_subset_left
  apply ha (B ∪ S) (mem_powerset.mpr
    (union_subset (hB.trans inter_subset_left) (hS.trans hsub)))
  rw [sum_union hd, hb]
  exact Nat.sub_add_cancel (show z ≤ n by omega)

end Erdos361.Reciprocal
