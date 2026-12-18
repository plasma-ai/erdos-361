module

public import Erdos361.Exact.CriticalSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Odd terms above the middle of the progression at the join

Count indices down from the largest odd site. Taking just the
first floor(D / 2) indices works for either parity of D. A small
index sum follows from the restricted sum bound. Larger sums
lie inside the range of the dense interval estimate.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem odd_low_indices {k D H s : ℕ} {X : Finset ℕ}
    (hk : 6 ≤ k) (hX : X ⊆ Ioc 0 (D / 2)) (hh : D / 2 - X.card ≤ H)
    (hD : 1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D)
    (hl : k * H + k * (k + 1) / 2 ≤ s) (hu : 2 * s ≤ 3 * D + 2 * k) :
    ∃ B ⊆ X, B.card = k ∧ ∑ i ∈ B, i = s := by
  have hk₀ : 0 < k := by omega
  have hc := Nat.le_mul_of_pos_left (H + k) hk₀
  have hc' := Nat.le_mul_of_pos_left (k * (H + k)) hk₀
  have hcost : k * (k * (H + k)) ≤ (k + 2) * ((k + 2) * (H + k + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  rw [Nat.mul_assoc 1000] at hD
  rcases le_total s (D / 2) with h | h
  · have hpos : X ⊆ Icc 1 (D / 2) := fun i hi => mem_Icc.mpr (mem_Ioc.mp (hX hi))
    exact exists_restricted_sum hpos (by omega) (by omega)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left k hh) _).trans hl) (fun _ _ _ => by omega)
  · have hH : D / 2 - X.card = D / 2 - 0 - (X ∩ Ioc 0 (D / 2)).card := by
      rw [inter_eq_left.mpr hX, Nat.sub_zero]
    have hmul := Nat.mul_le_mul_left k (Nat.add_le_add_right hh k)
    have hmul' := Nat.mul_le_mul_left k hmul
    have hwidth := Nat.mul_le_mul_right (D / 2) hk
    obtain ⟨B, hB, hb, hs⟩ := exists_dense_interval_sum (k := k) (s := s)
      (by omega) hH (by rw [Nat.zero_add]; omega) (by omega)
    exact ⟨B, hB.trans inter_subset_left, hb, hs⟩

theorem outer_odd_low_top {k D V M n z H : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hv : 2 ∣ V) (hM : M = V + D) (hn : n = k * M + 2 * D)
    (hH : H = ((Ioc V M).filter (fun x => x % 2 = 1) \ A).card)
    (hD : 1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D)
    (hz : z % 2 = 0) (hl : 2 * D + 2 * k * H + k * (k + 1) ≤ z) (hu : z ≤ 5 * D) :
    ∃ B ⊆ A ∩ ((Ioc V M).filter (fun x => x % 2 = 1)), (∑ x ∈ B, x) + z = n := by
  let O := (Ioc V M).filter (fun x => x % 2 = 1)
  let I := Ioc 0 (D / 2)
  let c := 1 + D % 2
  let g (i : ℕ) := M + c - 2 * i
  let X := I.filter (fun i => g i ∈ A)
  have hXI : X ⊆ I := filter_subset _ _
  have hg (i : ℕ) (hi : i ∈ I) : g i ∈ O := by
    simp only [I, mem_Ioc] at hi
    simp only [O, mem_filter, mem_Ioc, g, c]
    omega
  have hinj : Set.InjOn g I := by
    intro i hi j hj he
    change i ∈ I at hi
    change j ∈ I at hj
    simp only [I, mem_Ioc] at hi hj
    unfold g at he
    omega
  have hholes : D / 2 - X.card ≤ H := by
    rw [hH, show D / 2 - X.card = (I \ X).card by
      rw [card_sdiff_of_subset hXI]; simp [I, Nat.card_Ioc]]
    refine card_le_card_of_injOn g ?_ (hinj.mono (fun _ hi => (mem_sdiff.mp hi).1))
    intro i hi
    obtain ⟨hiI, hiX⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hg i hiI, fun h => hiX (mem_filter.mpr ⟨hiI, h⟩)⟩
  let s := (z + k * c) / 2 - D
  have he : 2 ∣ k * c := dvd_mul_of_dvd_left hke c
  have hs : 2 * s + 2 * D = z + k * c := by unfold s; omega
  have hm : k * c ≤ 2 * k := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by unfold c; omega)
  rw [Nat.mul_assoc 2 k H] at hl
  obtain ⟨B, hB, hc, hb⟩ := odd_low_indices (s := s) hk hXI hholes hD (by omega) (by omega)
  refine ⟨B.image g, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp (hB hi)).2, hg i (hXI (hB hi))⟩
  · have hinjB : Set.InjOn g B := hinj.mono (fun _ hi => hXI (hB hi))
    rw [sum_image hinjB]
    have h : (∑ i ∈ B, g i) + 2 * (∑ i ∈ B, i) = k * (M + c) := by
      rw [mul_sum, ← sum_add_distrib, ← hc, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ioc.mp (hXI (hB hi))
      unfold g
      omega
    rw [Nat.mul_add] at h
    omega

end Erdos361.Reciprocal
