module

public import Erdos361.Exact.SevenMoreRank
import Mathlib.Data.Finset.Max

/-! # The three nonzero classes for the order-seven count -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The lower bounds at the three thresholds and the count after
charging missing multiples. -/
structure SevenMoreClasses (A X Y Z : Finset ℕ) (M n : ℕ) : Prop where
  one : ∀ x ∈ X, x ∈ A ∧ x ≤ M ∧ 7 ∣ x + n ∧ 1000 * (n / 6) ≤ 1000 * x + n
  two : ∀ x ∈ Y, x ∈ A ∧ x ≤ M ∧ 7 ∣ x + 2 * n ∧ 1000 * (n / 3) ≤ 1000 * x + n
  three : ∀ x ∈ Z, x ∈ A ∧ x ≤ M ∧ 7 ∣ x + 3 * n ∧ 1000 * (n / 2) ≤ 1000 * x + n
  low : M < n / 2 → Z.card = 0
  count : A.card + (multiplesInInterval M 7 \ A).card ≤ M / 7 + X.card + Y.card + Z.card

theorem seven_more_classes {A : Finset ℕ} {M n : ℕ} (h7 : ¬ 7 ∣ n)
    (hA : A ⊆ Icc 1 M) (hs : SevenMoreShape M n A) :
    SevenMoreClasses A (sevenMoreClass A n 1) (sevenMoreClass A n 2) (sevenMoreClass A n 3) M n := by
  let X := sevenMoreClass A n 1
  let Y := sevenMoreClass A n 2
  let Z := sevenMoreClass A n 3
  constructor
  · intro x hx
    obtain ⟨hxA, hd⟩ := mem_filter.mp hx
    exact ⟨hxA, (mem_Icc.mp (hA hxA)).2, by omega, by have := hs x hxA; omega⟩
  · intro x hx
    obtain ⟨hxA, hd⟩ := mem_filter.mp hx
    exact ⟨hxA, (mem_Icc.mp (hA hxA)).2, hd, by have := hs x hxA; omega⟩
  · intro x hx
    obtain ⟨hxA, hd⟩ := mem_filter.mp hx
    exact ⟨hxA, (mem_Icc.mp (hA hxA)).2, hd, by have := hs x hxA; omega⟩
  · intro hm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxA, hd⟩ := mem_filter.mp hx
    have := hs x hxA
    omega
  · let D := multiplesInInterval M 7
    have hc : A ⊆ D ∩ A ∪ X ∪ Y ∪ Z := by
      intro x hx
      simp only [X, Y, Z, sevenMoreClass, mem_union, mem_inter, mem_filter, hx, and_true,
        true_and, one_mul]
      rcases hs x hx with h | h | h | h
      · obtain ⟨hl, hu⟩ := mem_Icc.mp (hA hx)
        exact Or.inl (Or.inl (Or.inl (mem_image.mpr ⟨x / 7,
          mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' h⟩)))
      · exact Or.inl (Or.inl (Or.inr h.1))
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.2.1
    have := card_le_card hc
    have := card_union_le (D ∩ A ∪ X ∪ Y) Z
    have := card_union_le (D ∩ A ∪ X) Y
    have := card_union_le (D ∩ A) X
    have := card_sdiff_add_card_inter D A
    have hd : D.card = M / 7 := multiplesInInterval_card M (by decide)
    change A.card + (D \ A).card ≤ M / 7 + X.card + Y.card + Z.card
    omega

/-- A whole class can gain at most the width of the slack at its
threshold divided by seven, plus the boundary term. -/
theorem seven_more_cap {X : Finset ℕ} {n M t : ℕ} (ht : t ≤ M)
    (hX : ∀ x ∈ X, x ≤ M ∧ x % 7 = t % 7 ∧ 1000 * t ≤ 1000 * x + n) :
    7 * X.card ≤ 7 * ((M - t) / 7) + n / 1000 + 7 := by
  have h := seven_more_rank (X := X) (x := t - n / 1000) ht (by
    intro y hy
    obtain ⟨hM, hmod, hl⟩ := hX y hy
    exact ⟨by omega, hM, hmod⟩) (by unfold sevenMoreTop; omega)
  unfold sevenMoreTop at h
  omega

/-- The first element controls the size of a nonempty progression.
The same estimate applies after removing the first element. -/
theorem seven_more_first {X : Finset ℕ} {M t : ℕ} (ht : t ≤ M)
    (hX : ∀ x ∈ X, x ≤ M ∧ x % 7 = t % 7) (hne : X.Nonempty) :
    ∃ x ∈ X, 7 * X.card + x ≤ sevenMoreTop M t + 7 := by
  let x := X.min' hne
  have hx : x ∈ X := X.min'_mem _
  have := (hX x hx).1
  exact ⟨x, hx, seven_more_rank ht (fun y hy => ⟨X.min'_le _ hy, hX y hy⟩)
    (by unfold sevenMoreTop; omega)⟩

end Erdos361.Reciprocal
