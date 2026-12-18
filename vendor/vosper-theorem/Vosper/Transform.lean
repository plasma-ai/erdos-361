/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Vosper.Basic

/-!
# The Davenport transform

The Davenport transform of a pair `(A, B)` at `e` is the set of `b ∈ B`
for which `e - b` is missing from `A + B`.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

/-- The Davenport transform of `(A, B)` at `e`: the `b ∈ B` with `e - b ∉ A + B`. -/
def davenportTransform (A B : Finset (ZMod p)) (e : ZMod p) : Finset (ZMod p) :=
  B.filter fun b => e - b ∉ A + B

/-- The rest of `B`: the `b ∈ B` with `e - b ∈ A + B`. -/
def davenportRemainder (A B : Finset (ZMod p)) (e : ZMod p) : Finset (ZMod p) :=
  B.filter fun b => e - b ∈ A + B

/-- The transform and the remainder partition `B`. -/
lemma davenport_partition (A B : Finset (ZMod p)) (e : ZMod p) :
    davenportTransform A B e ∪ davenportRemainder A B e = B ∧
      davenportTransform A B e ∩ davenportRemainder A B e = ∅ := by
  constructor
  · ext b
    simp [davenportTransform, davenportRemainder]
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb
      by_cases h : e - b ∈ A + B
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, h⟩
  · ext b
    simp [davenportTransform, davenportRemainder]
    intro _ hnotin _ hin
    exact hnotin hin

/-- The Davenport transform is a subset of `B`. -/
lemma davenportTransform_subset (A B : Finset (ZMod p)) (e : ZMod p) :
    davenportTransform A B e ⊆ B :=
  filter_subset _ _

/-- The sizes of the transform and the remainder add up to `#B`. -/
lemma card_davenport_add (A B : Finset (ZMod p)) (e : ZMod p) :
    #(davenportTransform A B e) + #(davenportRemainder A B e) = #B := by
  have ⟨hu, hi⟩ := davenport_partition A B e
  have := card_union_of_disjoint (by simpa [disjoint_iff_inter_eq_empty] using hi)
    (s := davenportTransform A B e) (t := davenportRemainder A B e)
  simpa [hu] using this.symm

/-- Membership in the Davenport transform. -/
lemma mem_davenportTransform {A B : Finset (ZMod p)} {e b : ZMod p} :
    b ∈ davenportTransform A B e ↔ b ∈ B ∧ e - b ∉ A + B :=
  mem_filter

/-- Membership in the remainder. -/
lemma mem_davenportRemainder {A B : Finset (ZMod p)} {e b : ZMod p} :
    b ∈ davenportRemainder A B e ↔ b ∈ B ∧ e - b ∈ A + B :=
  mem_filter

/-- A two-element set containing `0` is `{0, d}` for some `d ≠ 0`. -/
lemma card_two_zero {B : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ B) (h2 : #B = 2) :
    ∃ d, d ≠ 0 ∧ B = {0, d} := by
  have hcard : #(B.erase 0) = 1 := by
    rw [card_erase_of_mem h0, h2]
  rcases card_eq_one.mp hcard with ⟨d, hd⟩
  have hd0 : d ≠ 0 := by
    intro hd0
    have : 0 ∈ B.erase 0 := by simp [hd, hd0]
    exact notMem_erase _ _ this
  refine ⟨d, hd0, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have : x ∈ B.erase 0 := mem_erase.mpr ⟨hx0, hx⟩
      have : x = d := by simpa [hd] using this
      simp [this]
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx0 | hxd
    · rw [hx0]
      exact h0
    · rw [hxd]
      have : d ∈ B.erase 0 := by simp [hd]
      exact (mem_erase.mp this).2

/-- If `A ∪ (d +ᵥ A)` has one more element than `A`, then `A` meets `d +ᵥ A` in all but one
point. -/
lemma overlap_of_pair (A : Finset (ZMod p)) {d : ZMod p}
    (heq : #(A ∪ (d +ᵥ A)) = #A + 1) :
    #(A ∩ (d +ᵥ A)) = #A - 1 := by
  have h := card_union_add_card_inter A (d +ᵥ A)
  have hv : #(d +ᵥ A) = #A := card_vadd d A
  omega

end Vosper
