module

public import Erdos361.Exact.ElevenRampOrderDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting residue classes at three tenths

A nonzero class with fewer than ten terms costs at most nine sites.
In every larger class the tenth term is bounded by comparison with
the final segment of the same size.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count sites of a single class by their distance from the upper endpoint. -/
private theorem eleven_tail {v : ℕ} {A : Finset ℕ} {z : ZMod 11} {B : Finset ℕ} {m : ℕ}
    (hA : A ⊆ Finset.Icc 1 (3 * v)) (hB : B ⊆ elevenOrderClass A z)
    (hnear : ∀ x ∈ B, 3 * v < x + 11 * m) :
    B.card ≤ m := by
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun x => (3 * v - x) / 11)
  · intro x hx
    have h := hnear x hx
    have := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp (hB hx)).1)).2
    exact Finset.mem_range.mpr (by dsimp; omega)
  · intro x hx y hy he
    obtain ⟨hxA, hxz⟩ := Finset.mem_filter.mp (hB hx)
    obtain ⟨hyA, hyz⟩ := Finset.mem_filter.mp (hB hy)
    have hm := (ZMod.natCast_eq_natCast_iff' x y 11).mp (hxz.trans hyz.symm)
    have := (Finset.mem_Icc.mp (hA hxA)).2
    have := (Finset.mem_Icc.mp (hA hyA)).2
    dsimp at he
    omega

/-- There must be many terms in nonzero classes with at least ten terms. -/
theorem eleven_total {v : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (3 * v))
    (hsize : 6 * v / 11 ≤ A.card + 10) :
    3 * v ≤ 11 * (∑ z ∈ elevenRich A, (elevenOrderClass A z).card) + 1500 := by
  let P (z : ZMod 11) := z ≠ 0 ∧ 10 ≤ (elevenOrderClass A z).card
  let f (z : ZMod 11) := (elevenOrderClass A z).card
  have hc : A.card = ∑ z : ZMod 11, f z :=
    Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod 11))
      (fun _ _ => Finset.mem_univ _)
  have hz : f 0 ≤ 3 * v / 11 + 1 := by
    apply eleven_tail hA (Finset.Subset.refl _)
    intro x hx
    have := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).1
    omega
  have hbound (z : ZMod 11) (_ : z ∈ Finset.univ) :
      f z ≤ (if P z then f z else 0) + (if z = 0 then f 0 else 0) + 9 := by
    by_cases h : z = 0
    · subst z
      simp [P]
    by_cases hp : P z
    · simp [hp, h]
    have hsmall : f z < 10 := Nat.lt_of_not_ge (fun hl => hp ⟨h, hl⟩)
    rw [ite_eq_right hp, ite_eq_right h]
    omega
  have hs := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  simp only [Finset.mem_univ, ite_true] at hs
  change (∑ z, f z) ≤ (∑ z ∈ elevenRich A, (elevenOrderClass A z).card) + f 0 + 11 * 9 at hs
  omega

/-- At least ten terms occur by the tenth site of the final segment. -/
theorem eleven_tenth {v : ℕ} {A : Finset ℕ} {z : ZMod 11}
    (hA : A ⊆ Finset.Icc 1 (3 * v)) (hz : z ∈ elevenRich A) :
    10 ≤ ((elevenOrderClass A z).filter fun x => x ≤ 3 * v + 110 - 11 * (elevenOrderClass A z).card).card := by
  let C := elevenOrderClass A z
  let P (x : ℕ) := x ≤ 3 * v + 110 - 11 * C.card
  have hsize : 10 ≤ C.card := (Finset.mem_filter.mp hz).2.2
  have htail : (C.filter fun x => ¬ P x).card ≤ C.card - 10 := by
    apply eleven_tail hA (Finset.filter_subset _ _)
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold P at h
    omega
  have := C.card_filter_add_card_filter_not P
  change 10 ≤ (C.filter P).card
  omega

end Erdos361.Reciprocal
