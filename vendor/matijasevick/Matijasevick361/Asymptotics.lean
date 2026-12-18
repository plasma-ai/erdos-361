/-
Copyright (c) 2026 matejasevick
Released under the MIT license as described in ../LICENSE.

`goodcoreM_fresh_pair` generalizes `good_fresh_pair` in
`erdos361/Erdos361/BasileGlue.lean` from Principia Math's
Principia-Math-Solutions, committed there by ChristianKudeba on 2026-07-28 and
released under the Apache 2.0 license as described in ../LICENSE-APACHE.

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Mathlib.Data.Finset.Card

@[expose] public section

open scoped Classical

namespace Erdos361Asymptotics

/-- Left ends `x < g` of three-term progressions `x, g, 2g - x` of `A` centred at `g`. -/
def apPairs (A : Finset ℕ) (g : ℕ) : Finset ℕ := A.filter (fun x => x < g ∧ 2 * g - x ∈ A)

/-- `G` is an `m`-good core of `A`: `G ⊆ A` and every `g ∈ G` is the midpoint of at least `m`
three-term progressions of `A`. -/
def GoodCoreM (A G : Finset ℕ) (m : ℕ) : Prop := G ⊆ A ∧ ∀ g ∈ G, m ≤ (apPairs A g).card

/-- A good element has a pair `{x, 2g - x} ⊆ A` avoiding any set `S` with `|S| < m`. -/
lemma goodcoreM_fresh_pair (A G : Finset ℕ) (m : ℕ) (hgood : GoodCoreM A G m) {g : ℕ}
    (hg : g ∈ G) (S : Finset ℕ) (hS : S.card + 1 ≤ m) :
    ∃ x, x ∈ A ∧ (2 * g - x) ∈ A ∧ x < g ∧ x ∉ S ∧ (2 * g - x) ∉ S := by
  set P : Finset ℕ := apPairs A g with hP
  have hPcard : m ≤ P.card := hgood.2 g hg
  have hmem : ∀ x ∈ P, x ∈ A ∧ x < g ∧ 2 * g - x ∈ A := by
    intro x hx
    rw [hP, apPairs, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  set Bl : Finset ℕ := P.filter (fun x => x ∈ S ∨ 2 * g - x ∈ S) with hBl
  have hBlcard : Bl.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun x => if x ∈ S then x else 2 * g - x)
    · intro x hx
      simp only [Finset.mem_coe, hBl, Finset.mem_filter] at hx
      by_cases hxS : x ∈ S
      · simp [hxS]
      · rcases hx.2 with h | h
        · exact absurd h hxS
        · simpa [hxS] using h
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, hBl, Finset.mem_filter] at hx₁ hx₂
      have hlt₁ := (hmem x₁ hx₁.1).2.1
      have hlt₂ := (hmem x₂ hx₂.1).2.1
      by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S <;>
        simp only [h1, h2, ite_true, ite_false] at heq <;> omega
  have hfree : (P \ Bl).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hfree
  rw [Finset.mem_sdiff] at hx
  obtain ⟨hxP, hxnBl⟩ := hx
  have hxm := hmem x hxP
  refine ⟨x, hxm.1, hxm.2.2, hxm.2.1, ?_, ?_⟩
  · intro hxS; exact hxnBl (by rw [hBl, Finset.mem_filter]; exact ⟨hxP, Or.inl hxS⟩)
  · intro hxS; exact hxnBl (by rw [hBl, Finset.mem_filter]; exact ⟨hxP, Or.inr hxS⟩)

end Erdos361Asymptotics
