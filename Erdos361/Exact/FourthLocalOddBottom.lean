module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The lower odd progression at seven thirtieths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Compress each odd term to its index in the progression. An excess below
6D supplies six distinct indices of sum 15D + 3, hence six terms of sum 30D. -/
theorem fourth_local_odd_bottom {D : ℕ} {A : Finset ℕ} (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D)
    (ha : Avoids A (30 * D))
    (hsmall : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 1 → 5 * D ≤ x + D / 10 ^ 8) :
    ((A ∩ Icc 1 (6 * D)).filter (fun x => x % 2 = 1)).card ≤ D / 2 + 4 := by
  let C := (A ∩ Icc 1 (6 * D)).filter (fun x => x % 2 = 1)
  let f (x : ℕ) := (x + 1) / 2
  let g (y : ℕ) := 2 * y - 1
  let B := C.image f
  change C.card ≤ _
  by_contra! hc
  have hf : Set.InjOn f C := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    dsimp [f] at he
    omega
  rw [← show B.card = C.card from card_image_of_injOn hf] at hc
  have hcard := Nat.mul_lt_mul_of_pos_right hc (by decide : 0 < 2)
  rw [Nat.add_mul, Nat.div_mul_cancel hd] at hcard
  have hr (y : ℕ) (hy : y ∈ B) :
      1 ≤ y ∧ y ≤ 3 * D ∧ g y ∈ A ∧ 5 * D ≤ 2 * y + D / 10 ^ 8 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, hodd⟩ := mem_filter.mp hx
    obtain ⟨hA, hx⟩ := mem_inter.mp hx
    have h := mem_Icc.mp hx
    have hb := hsmall x hA (by omega) hodd
    have hg : g (f x) = x := by dsimp [g, f]; omega
    rw [hg]
    dsimp [f]
    exact ⟨by omega, by omega, hA, by omega⟩
  have hb : B ⊆ Icc 1 (3 * D) := fun y hy => mem_Icc.mpr ⟨(hr y hy).1, (hr y hy).2.1⟩
  have hupper (S : Finset ℕ) (hS : S ⊆ B) (hs : S.card = 6 - 1) :
      15 * D + 3 ≤ 3 * D + ∑ y ∈ S, y := by
    have h := sum_le_sum (s := S) (f := fun _ => 5 * D - D / 10 ^ 8) (g := fun y => 2 * y)
      (fun y hy => Nat.sub_le_iff_le_add.mpr (hr y (hS hy)).2.2.2)
    rw [sum_const, smul_eq_mul, hs, ← Finset.mul_sum] at h
    omega
  obtain ⟨S, hS, hsc, hsum⟩ := exists_restricted_sum (s := 15 * D + 3) (j := 6) hb
    (by decide) (by omega) (by omega) hupper
  have hg : Set.InjOn g S := by
    intro x hx y hy he
    have hx' := (hr x (hS hx)).1
    have hy' := (hr y (hS hy)).1
    dsimp [g] at he
    omega
  apply ha (S.image g) (mem_powerset.mpr (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (hr y (hS hy)).2.2.1))
  rw [sum_image hg]
  have hp : ∑ y ∈ S, (g y + 1) = ∑ y ∈ S, 2 * y := by
    apply sum_congr rfl
    intro y hy
    have := (hr y (hS hy)).1
    dsimp [g]
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, hsc, ← Finset.mul_sum, hsum] at hp
  omega

end Erdos361.Reciprocal
