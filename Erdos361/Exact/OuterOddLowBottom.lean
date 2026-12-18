module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.RestrictedSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The lower odd progression at the outer joins -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Compress each odd term to its index in the progression. The even number
of summands makes the target integral for both parities of the band width. -/
theorem outer_odd_low_bottom {k D : ℕ} {A : Finset ℕ} (hk : 6 ≤ k) (hk2 : 2 ∣ k)
    (hn : 1000 * (k + 2) ^ 2 ≤ D) (ha : Avoids A ((k + 2) * ((k + 1) * D)))
    (hsmall : ∀ x ∈ A, x % 2 = 1 → (k + 1) * D ≤ x + D / (10 * (k + 2))) :
    (A.filter (fun x => x ≤ (k + 2) * D ∧ x % 2 = 1)).card ≤ D / 2 + k + 2 := by
  let m := k + 2
  let U := (k + 1) * D
  let W := (U + D + 1) / 2
  let E := D / (10 * m)
  let s := m * (U + 1) / 2
  change 1000 * m ^ 2 ≤ D at hn
  change Avoids A (m * U) at ha
  have hm : 2 ≤ m := (show 2 ≤ 6 by decide).trans (hk.trans (Nat.le_add_right _ _))
  have hm2 : 2 ∣ m := dvd_add hk2 (dvd_refl 2)
  have hs : 2 * s = m * U + m := by
    unfold s
    rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_left hm2 _), Nat.mul_add, Nat.mul_one]
  let C := A.filter (fun x => x ≤ (k + 2) * D ∧ x % 2 = 1)
  let f (x : ℕ) := (x + 1) / 2
  let g (y : ℕ) := 2 * y - 1
  let B := C.image f
  change C.card ≤ _
  by_contra! hc
  have hf : Set.InjOn f C := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2.2
    have hy' := (mem_filter.mp hy).2.2
    dsimp [f] at he
    omega
  rw [← show B.card = C.card from card_image_of_injOn hf] at hc
  have hr (y : ℕ) (hy : y ∈ B) :
      1 ≤ y ∧ y ≤ W ∧ g y ∈ A ∧ U ≤ 2 * y + E := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hA, hx, hodd⟩ := mem_filter.mp hx
    have hl : U ≤ x + E := hsmall x hA hodd
    rw [show (k + 2) * D = U + D from Nat.succ_mul (k + 1) D] at hx
    have hg : g (f x) = x := by dsimp [g, f]; omega
    rw [hg]
    dsimp [f, W]
    exact ⟨by omega, by omega, hA, by omega⟩
  have hb : B ⊆ Icc 1 W := fun y hy => mem_Icc.mpr ⟨(hr y hy).1, (hr y hy).2.1⟩
  have hlower : m * (W - B.card) + m * (m + 1) / 2 ≤ s := by
    have hB := card_le_card hb
    rw [Nat.card_Icc] at hB
    have hgap : 2 * (W - B.card) + (m + 1) ≤ U + 1 := by omega
    have h := Nat.mul_le_mul_left m hgap
    rw [Nat.mul_add, Nat.mul_left_comm m 2, Nat.mul_add m U, Nat.mul_one] at h
    omega
  have hupper (S : Finset ℕ) (hS : S ⊆ B) (hcS : S.card = m - 1) :
      s ≤ W + ∑ y ∈ S, y := by
    have h := sum_le_sum (s := S) (f := fun _ => U) (g := fun y => 2 * y + E)
      (fun y hy => (hr y (hS hy)).2.2.2)
    have hsize : S.card = k + 1 := by omega
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      ← Finset.mul_sum, hsize] at h
    have hE : 10 * m * E ≤ D := Nat.mul_div_le D (10 * m)
    rw [Nat.mul_assoc] at hE
    have he := Nat.mul_le_mul_right E (show k + 1 ≤ m by omega)
    have hlarge : m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hu : m * U = (k + 1) * U + U := Nat.succ_mul (k + 1) U
    omega
  obtain ⟨S, hS, hsc, hsum⟩ := exists_restricted_sum hb hm (by omega) hlower hupper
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
