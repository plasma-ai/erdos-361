module

public import Erdos361.Exact.CriticalSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Four odd terms from the upper half of the progression

Index the odd sites downwards from 7D − 1. The restricted sum
bound handles small index sums. Larger sums lie far enough from
both ends to apply the dense interval estimate.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem fourth_local_odd_top {D z : ℕ} {A : Finset ℕ} (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D)
    (hh : 10 ^ 14 * (((Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1)) \ A).card ≤ D)
    (hz : z % 2 = 0)
    (hl : 2 * D + 8 * (((Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1)) \ A).card + 20 ≤ z)
    (hu : z ≤ 5 * D) :
    ∃ B ⊆ A ∩ ((Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1)),
      (∑ x ∈ B, x) + z = 30 * D := by
  let O := (Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1)
  let I := Ioc 0 (D / 2)
  let g (i : ℕ) := 7 * D + 1 - 2 * i
  let X := I.filter (fun i => g i ∈ A)
  have hXI : X ⊆ I := filter_subset _ _
  have hg (i : ℕ) (hi : i ∈ I) : g i ∈ O := by
    simp only [I, mem_Ioc] at hi
    simp only [O, mem_filter, mem_Ioc, g]
    omega
  have hinj : Set.InjOn g I := by
    intro i hi j hj he
    change i ∈ I at hi
    change j ∈ I at hj
    simp only [I, mem_Ioc] at hi hj
    unfold g at he
    omega
  have hholes : D / 2 - X.card ≤ (O \ A).card := by
    rw [show D / 2 - X.card = (I \ X).card by
      rw [card_sdiff_of_subset hXI]; simp [I, Nat.card_Ioc]]
    refine card_le_card_of_injOn g ?_ (hinj.mono (fun _ hi => (mem_sdiff.mp hi).1))
    intro i hi
    obtain ⟨hiI, hiX⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hg i hiI, fun h => hiX (mem_filter.mpr ⟨hiI, h⟩)⟩
  change 10 ^ 14 * (O \ A).card ≤ D at hh
  change 2 * D + 8 * (O \ A).card + 20 ≤ z at hl
  have hchoose : ∃ B ⊆ X, B.card = 4 ∧ ∑ i ∈ B, i = z / 2 - D + 2 := by
    rcases le_total (z / 2 - D + 2) (D / 2) with h | h
    · have hX : X ⊆ Icc 1 (D / 2) := fun i hi => mem_Icc.mpr (mem_Ioc.mp (hXI hi))
      exact exists_restricted_sum hX (by decide) (by omega) (by omega) (fun _ _ _ => by omega)
    · have hH : D / 2 - X.card = D / 2 - 0 - (X ∩ Ioc 0 (D / 2)).card := by
        rw [inter_eq_left.mpr hXI, Nat.sub_zero]
      obtain ⟨B, hB, hc, hs⟩ := exists_dense_interval_sum (k := 4) (s := z / 2 - D + 2)
        (by decide) hH (by omega) (by omega)
      exact ⟨B, hB.trans inter_subset_left, hc, hs⟩
  obtain ⟨B, hB, hc, hs⟩ := hchoose
  refine ⟨B.image g, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp (hB hi)).2, hg i (hXI (hB hi))⟩
  · have hinjB : Set.InjOn g B := hinj.mono (fun _ hi => hXI (hB hi))
    rw [sum_image hinjB]
    have h : (∑ i ∈ B, g i) + 2 * (∑ i ∈ B, i) = 4 * (7 * D + 1) := by
      rw [mul_sum, ← sum_add_distrib, ← hc, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ioc.mp (hXI (hB hi))
      unfold g
      omega
    omega

end Erdos361.Reciprocal
