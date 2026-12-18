module

public import Erdos361.Exact.OuterPlateauDense
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Sums in the dense odd progression at an outer join -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- After indexing the odd sites by consecutive positive integers,
the target changes from y to (y + j) / 2. The parity condition makes
this an integer, including when the starting endpoint is odd. -/
theorem outer_odd_dense {k U N T j y : ℕ} {A : Finset ℕ}
    (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card +
      k + 2)) ≤ T)
    (hj : 2 ≤ j) (hk : j ≤ k + 2) (hl : j * U + T ≤ y) (hu : y + T ≤ j * N)
    (hy : y % 2 = j % 2) :
    ∃ S ⊆ A ∩ ((Ioc U N).filter (fun x => x % 2 = 1)), S.card = j ∧ ∑ x ∈ S, x = y := by
  let u := (U + 1) / 2
  let v := (N + 1) / 2
  let f (i : ℕ) := 2 * i - 1
  let B := (Ioc u v).filter (fun i => f i ∈ A)
  let O := (Ioc U N).filter (fun x => x % 2 = 1)
  let W := (k + 2) * ((k + 2) * ((O \ A).card + (k + 2)))
  have hf (i : ℕ) (hi : i ∈ Ioc u v) : f i ∈ O ∧ f i + 1 = 2 * i := by
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
    simp only [O, mem_filter, mem_Ioc, f]
    unfold u at hl
    unfold v at hr
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    unfold f at hab
    omega
  have hholes : (Ioc u v \ B).card ≤ (O \ A).card := by
    refine card_le_card_of_injOn f ?_ hinj.injOn
    intro i hi
    obtain ⟨hi, hiB⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(hf i hi).1, fun h => hiB (mem_filter.mpr ⟨hi, h⟩)⟩
  have hbound : (k + 2) * ((k + 2) * ((Ioc u v \ B).card + (k + 2))) ≤ W :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hholes _))
  have hT : 10 * W ≤ T := by
    rw [Nat.mul_assoc, Nat.add_assoc _ k 2] at hH
    exact hH
  have hjW : j ≤ W := by
    have hl (x : ℕ) : x ≤ (k + 2) * x := Nat.le_mul_of_pos_left _ (by omega)
    exact hk.trans ((Nat.le_add_left _ _).trans ((hl _).trans (hl _)))
  have hlo := Nat.mul_le_mul_left j (show 2 * u ≤ U + 1 by unfold u; omega)
  have hhi := Nat.mul_le_mul_left j (show N ≤ 2 * v by unfold v; omega)
  rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_one] at hlo
  rw [Nat.mul_left_comm] at hhi
  obtain ⟨S, hS, hc, hsum⟩ := outer_plateau_dense (y := (y + j) / 2) hbound hj hk
    (by omega) (by omega)
  refine ⟨S.image f, ?_, card_image_of_injective _ hinj |>.trans hc, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hiB, hiI⟩ := mem_inter.mp (hS hi)
    exact mem_inter.mpr ⟨(mem_filter.mp hiB).2, (hf i hiI).1⟩
  · rw [sum_image hinj.injOn]
    have he : (∑ i ∈ S, f i) + S.card = 2 * ∑ i ∈ S, i := by
      calc
        _ = (∑ i ∈ S, f i) + ∑ _i ∈ S, (1 : ℕ) := by simp
        _ = _ := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i hi => (hf i (mem_inter.mp (hS hi)).2).2
    omega

end Erdos361.Reciprocal
