module

public import Erdos361.Exact.FifthThirteenDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Occupancy from the total count modulo thirteen

The lower edge of each class bounds its gain above the strict
progression count. The combined gain cannot compensate for an
active class with fewer than twelve terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Counting backwards by steps of thirteen bounds the size of each class. -/
private theorem fifth_thirteen_class_bound {A : Finset ℕ} {v M g j : ℕ}
    (hA : A ⊆ Finset.Icc 1 M) (hedge : ∀ y ∈ fifthThirteenClass A v j, j * v ≤ y + g / 1000) :
    (fifthThirteenClass A v j).card ≤ (M - j * v) / 13 + g / 1000 + 1 := by
  rw [← Finset.card_range ((M - j * v) / 13 + g / 1000 + 1)]
  apply Finset.card_le_card_of_injOn (fun x => (M - x) / 13)
  · intro x hx
    have := hedge x hx
    exact Finset.mem_range.mpr (by dsimp; omega)
  · intro x hx y hy heq
    obtain ⟨hxA, hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA, hyj⟩ := Finset.mem_filter.mp hy
    have := (Finset.mem_Icc.mp (hA hxA)).2
    have := (Finset.mem_Icc.mp (hA hyA)).2
    unfold Nat.ModEq at hxj hyj
    dsimp at heq
    omega

/-- The strict total count forces twelve representatives in each
active class, with no separate density hypothesis on that class. -/
theorem fifth_thirteen_many {A : Finset ℕ} {v M m g : ℕ} (hg : 1000000 ≤ g)
    (hm : m ≤ 9) (hmargin : m * v + g ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (hclass : ∀ x ∈ A, ∃ j : ℕ, j ≤ m ∧ x ≡ j * v [MOD 13])
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hsize : (∑ j ∈ Finset.range (m + 1), (M - j * v) / 13) ≤ A.card) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → 12 ≤ (fifthThirteenClass A v j).card := by
  intro j _ hj
  by_contra! hsmall
  have hsub : A ⊆ (Finset.range (m + 1)).biUnion (fifthThirteenClass A v) := by
    intro x hx
    obtain ⟨i, hi, hmod⟩ := hclass x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx, hmod⟩⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hbound (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      (fifthThirteenClass A v i).card + (if i = j then g / 13 else 0) ≤
      (M - i * v) / 13 + (g / 1000 + 12) := by
    split
    · subst i
      have := Nat.mul_le_mul_right v hj
      omega
    · have hi' := Finset.mem_range.mp hi
      have h := fifth_thirteen_class_bound (v := v) (j := i) (g := g) hA (by
        intro y hy
        obtain ⟨hyA, hmod⟩ := Finset.mem_filter.mp hy
        exact hedge y hyA i (by omega) hmod)
      omega
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_range] at hsum
  have := Nat.mul_le_mul_right (g / 1000 + 12) (show m + 1 ≤ 10 by omega)
  omega

end Erdos361.Reciprocal
