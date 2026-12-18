/-
Copyright (c) 2026 Matt Palmer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matt Palmer

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Basic

/-!
# Translations and sumsets in `ZMod p`

Basic translation and sumset facts used throughout the Vosper development.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Vosper

variable {p : ℕ}

/-- A prime `p` is nonzero. -/
lemma prime_neZero (hp : p.Prime) : NeZero p := ⟨hp.ne_zero⟩

/-- `ZMod p` has `p` elements. -/
lemma card_univ_zmod [NeZero p] : #(univ : Finset (ZMod p)) = p := by
  simp [card_univ, ZMod.card]

/-- Translation preserves the size of a finset. -/
lemma card_vadd (c : ZMod p) (A : Finset (ZMod p)) : #(c +ᵥ A) = #A :=
  card_vadd_finset c A

/-- Membership in a translate. -/
lemma mem_vadd_iff {c : ZMod p} {A : Finset (ZMod p)} {x : ZMod p} :
    x ∈ c +ᵥ A ↔ x - c ∈ A := by
  constructor
  · intro hx
    rcases mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    simpa [vadd_eq_add] using hy
  · intro hx
    refine mem_vadd_finset.mpr ⟨x - c, hx, ?_⟩
    simp [vadd_eq_add]

/-- Negation preserves the size of a finset. -/
lemma card_neg_image (A : Finset (ZMod p)) : #(A.image fun x => -x) = #A :=
  card_image_of_injective A neg_injective

/-- The reflection `b ↦ e - b` preserves the size of a finset. -/
lemma card_sub_const (e : ZMod p) (A : Finset (ZMod p)) :
    #(A.image fun b => e - b) = #A :=
  card_image_of_injective A (fun b₁ b₂ h => by
    have := congrArg (fun z => e - z) h
    simpa using this)

/-- Adding the pair `{0, d}` to `A` gives `A` together with its translate by `d`. -/
lemma add_pair (A : Finset (ZMod p)) (d : ZMod p) :
    A + ({0, d} : Finset (ZMod p)) = A ∪ (d +ᵥ A) := by
  ext x
  constructor
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with hb0 | hbd
    · rw [hb0]
      exact mem_union_left _ (by simpa using ha)
    · rw [hbd]
      refine mem_union_right _ ?_
      exact mem_vadd_finset.mpr ⟨a, ha, add_comm d a⟩
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_add.mpr ⟨x, hx, 0, by simp, add_zero x⟩
    · rcases mem_vadd_finset.mp hx with ⟨a, ha, rfl⟩
      refine mem_add.mpr ⟨a, ha, d, by simp, ?_⟩
      simp [vadd_eq_add, add_comm]

/-- Translating the left summand translates the sumset. -/
lemma add_vadd_left (c : ZMod p) (A B : Finset (ZMod p)) :
    (c +ᵥ A) + B = c +ᵥ (A + B) := by
  ext x
  constructor
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    rcases mem_vadd_finset.mp ha with ⟨a0, ha0, rfl⟩
    refine mem_vadd_finset.mpr ⟨a0 + b, mem_add.mpr ⟨a0, ha0, b, hb, rfl⟩, ?_⟩
    simp [vadd_eq_add, add_assoc]
  · intro hx
    rcases mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    rcases mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine mem_add.mpr ⟨c +ᵥ a, mem_vadd_finset.mpr ⟨a, ha, rfl⟩, b, hb, ?_⟩
    simp [vadd_eq_add, add_assoc]

/-- Translating the right summand translates the sumset. -/
lemma add_vadd_right (c : ZMod p) (A B : Finset (ZMod p)) :
    A + (c +ᵥ B) = c +ᵥ (A + B) := by
  ext x
  constructor
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    rcases mem_vadd_finset.mp hb with ⟨b0, hb0, rfl⟩
    refine mem_vadd_finset.mpr ⟨a + b0, mem_add.mpr ⟨a, ha, b0, hb0, rfl⟩, ?_⟩
    simp [vadd_eq_add, add_left_comm]
  · intro hx
    rcases mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    rcases mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine mem_add.mpr ⟨a, ha, c +ᵥ b, mem_vadd_finset.mpr ⟨b, hb, rfl⟩, ?_⟩
    simp [vadd_eq_add, add_left_comm]

/-- A finset other than all of `ZMod p` has fewer than `p` elements. -/
lemma card_lt_of_ne_univ [NeZero p] {S : Finset (ZMod p)} (h : S ≠ univ) : #S < p := by
  have hle : #S ≤ p := by
    simpa [card_univ_zmod] using card_le_card (subset_univ (s := S))
  have hne : #S ≠ p := by
    intro heq
    exact h (eq_univ_of_card _ (by simpa [card_univ_zmod] using heq))
  omega

/-- A finset with at least two elements is nonempty. -/
lemma nonempty_of_two_le {α : Type*} {s : Finset α} (h : 2 ≤ #s) : s.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : (0 : ℕ) < 2) h)

end Vosper
