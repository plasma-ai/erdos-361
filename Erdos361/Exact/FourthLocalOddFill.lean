module

public import Erdos361.Exact.CriticalSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Completing sums in the odd progression at seven thirtieths

Index the odd sites by an interval of length D. The dense interval
bound gives distinct indices for each of the three required sums.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Five odds exclude small odd terms. Four exclude large even terms
in the prefix. Three exclude the odd terminal sites above it. -/
theorem fourth_local_odd_fill {D : ℕ} {A : Finset ℕ} (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D)
    (ha : Avoids A (30 * D))
    (hh : 10 ^ 14 * ((Ioc (5 * D) (7 * D - 1)).filter (fun x => x % 2 = 1) \ A).card ≤ D) :
    (∀ x ∈ A, x ≤ 7 * D → x % 2 = 1 → 5 * D ≤ x + D / 10 ^ 8) ∧
    (∀ x ∈ A, x ≤ 7 * D → x % 2 = 0 → x ≤ 2 * D + D / 10 ^ 8) ∧
    (∀ x : ℕ, x % 2 = 1 → 19 * D ≤ 2 * x → 2 * x ≤ 24 * D → x ∉ A) := by
  let f (i : ℕ) := 5 * D - 1 + 2 * i
  let B := (Ioc 0 D).filter (fun i => f i ∈ A)
  let H := (Ioc 0 D \ B).card
  have hinj : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  have hf (i : ℕ) (hi : i ∈ Ioc 0 D) :
      5 * D < f i ∧ f i ≤ 7 * D - 1 ∧ f i % 2 = 1 := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    unfold f
    omega
  have hH : H = D - 0 - (B ∩ Ioc 0 D).card := by
    have h := card_sdiff_add_card_inter (Ioc 0 D) B
    rw [inter_comm, Nat.card_Ioc] at h
    unfold H
    omega
  have hbound : 10 ^ 14 * H ≤ D := by
    refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ hinj.injOn)).trans hh
    intro i hi
    obtain ⟨hi, hiB⟩ := mem_sdiff.mp hi
    obtain ⟨hl, hu, ho⟩ := hf i hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, ho⟩,
      fun h => hiB (mem_filter.mpr ⟨hi, h⟩)⟩
  have hfill (x k z : ℕ) (hx : x ∈ A) (hout : x ≤ 5 * D ∨ 7 * D ≤ x ∨ x % 2 = 0)
      (hk : 2 ≤ k) (hl : k * (0 + H + k) ≤ z) (hu : z + k * (k * (H + k)) ≤ k * D)
      (he : x + (k * (5 * D - 1) + 2 * z) = 30 * D) : False := by
    obtain ⟨S, hS, hc, hsum⟩ := exists_dense_interval_sum hk hH hl hu
    have hsub : S.image f ⊆ A := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (mem_inter.mp (hS hi)).1).2
    have hxS : x ∉ S.image f := by
      intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hf i (mem_inter.mp (hS hi)).2
      omega
    apply ha (insert x (S.image f)) (mem_powerset.mpr (insert_subset hx hsub))
    rw [sum_insert hxS, sum_image hinj.injOn]
    unfold f
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hc, hsum]
    exact he
  refine ⟨?_, ?_, ?_⟩
  · intro x hx _ ho
    by_contra! h
    exact hfill x 5 ((5 * D + 5 - x) / 2) hx (Or.inl (by omega)) (by decide)
      (by omega) (by omega) (by omega)
  · intro x hx hu he
    by_contra! h
    exact hfill x 4 ((10 * D + 4 - x) / 2) hx (Or.inr (Or.inr he)) (by decide)
      (by omega) (by omega) (by omega)
  · intro x ho hl hu hx
    exact hfill x 3 ((15 * D + 3 - x) / 2) hx (Or.inr (Or.inl (by omega))) (by decide)
      (by omega) (by omega) (by omega)

end Erdos361.Reciprocal
