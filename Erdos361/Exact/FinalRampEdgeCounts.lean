module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting classes with twelve representatives in a prefix -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The terms in one residue class through the prefix. -/
def finalOrderClass {p : ℕ} (A : Finset ℕ) (z : ZMod p) : Finset ℕ :=
  A.filter fun x => (x : ZMod p) = z

/-- Twelve representatives suffice for every residue sum used at either prime. -/
def finalRich (p : ℕ) [NeZero p] (A : Finset ℕ) : Finset (ZMod p) :=
  Finset.univ.filter fun z => z ≠ 0 ∧ 12 ≤ (finalOrderClass A z).card

private theorem final_order_tail {p N m : ℕ} {A B : Finset ℕ} {z : ZMod p}
    (hp : p = 11 ∨ p = 13) (hA : A ⊆ Finset.Icc 1 N) (hB : B ⊆ finalOrderClass A z)
    (hnear : ∀ x ∈ B, N < x + p * m) :
    B.card ≤ m := by
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun x => (N - x) / p)
  · intro x hx
    have h := hnear x hx
    have := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp (hB hx)).1)).2
    exact Finset.mem_range.mpr (by dsimp; rcases hp with rfl | rfl <;> omega)
  · intro x hx y hy he
    obtain ⟨hxA, hxz⟩ := Finset.mem_filter.mp (hB hx)
    obtain ⟨hyA, hyz⟩ := Finset.mem_filter.mp (hB hy)
    have hm := (ZMod.natCast_eq_natCast_iff' x y p).mp (hxz.trans hyz.symm)
    have := (Finset.mem_Icc.mp (hA hxA)).2
    have := (Finset.mem_Icc.mp (hA hyA)).2
    dsimp at he
    rcases hp with rfl | rfl <;> omega

/-- The zero class and the small classes contribute only the baseline and a constant. -/
theorem final_order_total {p N : ℕ} [NeZero p] {A : Finset ℕ}
    (hp : p = 11 ∨ p = 13) (hA : A ⊆ Finset.Icc 1 N) :
    p * A.card ≤ p * (∑ z ∈ finalRich p A, (finalOrderClass A z).card) + N + 2000 := by
  let P (z : ZMod p) := z ≠ 0 ∧ 12 ≤ (finalOrderClass A z).card
  let f (z : ZMod p) := (finalOrderClass A z).card
  have hc : A.card = ∑ z : ZMod p, f z :=
    Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod p))
      (fun _ _ => Finset.mem_univ _)
  have hz : f 0 ≤ N / p + 1 := by
    apply final_order_tail hp hA (Finset.Subset.refl _)
    intro x hx
    have := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).1
    rcases hp with rfl | rfl <;> omega
  have hbound (z : ZMod p) (_ : z ∈ Finset.univ) :
      f z ≤ (if P z then f z else 0) + (if z = 0 then f 0 else 0) + 11 := by
    by_cases h : z = 0
    · subst z
      simp [P]
    by_cases hp : P z
    · simp [hp, h]
    have hsmall : f z < 12 := Nat.lt_of_not_ge (fun hl => hp ⟨h, hl⟩)
    rw [ite_eq_right hp, ite_eq_right h]
    omega
  have hs := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  simp only [Finset.mem_univ, ite_true] at hs
  change (∑ z, f z) ≤ (∑ z ∈ finalRich p A, (finalOrderClass A z).card) + f 0 + p * 11 at hs
  rcases hp with rfl | rfl <;> omega

/-- Comparison with a final segment gives an upper bound for the twelfth term. -/
theorem final_order_twelfth {p N : ℕ} [NeZero p] {A : Finset ℕ} {z : ZMod p}
    (hp : p = 11 ∨ p = 13) (hA : A ⊆ Finset.Icc 1 N) (hz : z ∈ finalRich p A) :
    12 ≤ ((finalOrderClass A z).filter fun x =>
      x ≤ N + p * 12 - p * (finalOrderClass A z).card).card := by
  let C := finalOrderClass A z
  let P (x : ℕ) := x ≤ N + p * 12 - p * C.card
  have hsize : 12 ≤ C.card := (Finset.mem_filter.mp hz).2.2
  have htail : (C.filter fun x => ¬ P x).card ≤ C.card - 12 := by
    apply final_order_tail hp hA (Finset.filter_subset _ _)
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold P at h
    rw [Nat.mul_sub]
    omega
  have := C.card_filter_add_card_filter_not P
  change 12 ≤ (C.filter P).card
  omega

end Erdos361.Reciprocal
