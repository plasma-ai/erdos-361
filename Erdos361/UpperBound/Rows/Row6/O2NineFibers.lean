module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # The two physical words of the order-nine consecutive triple

A pair of distinct supported fibers has more members than one label period. A constant word can
also reach the target if its fiber is more than half full. When there are two such constant words
on different fibers, the total hole count forces one of their fibers to be more than half full. -/

@[expose] public section

namespace Erdos361.Row6

open Shared

/-- The constant-fiber words meeting the target use either the top pair or the middle triple. -/
def nineDiagonal (i : Fin 3) (α b : ZMod 9) : Prop :=
  (i = 0 ∧ α + α = b) ∨ (i = 1 ∧ α + α + α = b)

/-- One mixed word or two different constant-fiber words at the omitted target. -/
def nineWordHit (A : Fin 3 → Finset (ZMod 9)) (b : ZMod 9) : Prop :=
  (∃ α ∈ A 0, ∃ β ∈ A 0, α ≠ β ∧ α + β = b) ∨
  (∃ α ∈ A 1, ∃ β ∈ A 1, ∃ γ ∈ A 1, ¬ (α = β ∧ α = γ) ∧ α + β + γ = b) ∨
  ∃ (i j : Fin 3) (α β : ZMod 9), α ∈ A i ∧ β ∈ A j ∧
    (⟨i, α⟩ : Σ _ : Fin 3, ZMod 9) ≠ ⟨j, β⟩ ∧ nineDiagonal i α b ∧ nineDiagonal j β b

/-- The two words give a physical hit when the supports have fewer holes than one label period. -/
theorem false_of_nineWordHit {S : AddSubmonoid ℕ} {n x : ℕ} {T : Fin 3 → ℕ}
    {A : Fin 3 → Finset (ZMod 9)} (hxS : x ∈ S) (hx : 0 < x) (hnS : n ∉ S) (h9 : 9 ∣ x)
    (hbud₀ : T 0 + T 0 < n + x) (hbud₁ : 3 * T 1 < n + x) (hT₁ : T 1 ≤ n)
    (hholes : ∑ i, ∑ α ∈ A i, windowHoles S x 9 (T i) α < x / 9)
    (hhit : nineWordHit A (n : ZMod 9)) : False := by
  classical
  set φ := x / 9
  let F (i : Fin 3) (α : ZMod 9) := (windowFiber S x 9 (T i) α).card
  let H (i : Fin 3) (α : ZMod 9) := windowHoles S x 9 (T i) α
  let E := Finset.univ.sigma A
  have hs : ∑ p ∈ E, H p.1 p.2 < φ := by
    rwa [Finset.sum_sigma]
  have hEq (i : Fin 3) (α : ZMod 9) : H i α + F i α = φ := by
    have h : F i α ≤ φ := card_windowFiber_le_div (e := 9) (by norm_num) h9 (T i) α
    change φ - F i α + F i α = φ
    omega
  have hsize {i j : Fin 3} {α β : ZMod 9} (hα : α ∈ A i) (hβ : β ∈ A j)
      (hne : (⟨i, α⟩ : Σ _ : Fin 3, ZMod 9) ≠ ⟨j, β⟩) : φ < F i α + F j β := by
    have hsub : ({⟨i, α⟩, ⟨j, β⟩} : Finset (Σ _ : Fin 3, ZMod 9)) ⊆ E := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hα⟩
      · obtain rfl := Finset.mem_singleton.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hβ⟩
    have hp := Finset.sum_le_sum_of_subset (f := fun p : Σ _ : Fin 3, ZMod 9 => H p.1 p.2) hsub
    rw [Finset.sum_pair hne] at hp
    change H i α + H j β ≤ _ at hp
    have h₁ := hEq i α
    have h₂ := hEq j β
    omega
  have hocc {i : Fin 3} {α : ZMod 9} (hα : α ∈ A i) : 0 < F i α := by
    have h := Finset.single_le_sum (f := fun p : Σ _ : Fin 3, ZMod 9 => H p.1 p.2)
      (fun _ _ => Nat.zero_le _) (show (⟨i, α⟩ : Σ _ : Fin 3, ZMod 9) ∈ E from
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hα⟩)
    change H i α ≤ _ at h
    have h' := hEq i α
    omega
  have hpair {α β : ZMod 9} (hb : α + β = n) (hf : φ < F 0 α + F 0 β) : False :=
    hnS (mem_of_halfFull_windowFibers hxS hx (by norm_num) h9 hf hb.symm hbud₀)
  have htriple {α β γ : ZMod 9} (hb : α + β + γ = n) (hf : φ < F 1 α + F 1 β)
      (hγ : γ ∈ A 1) : False := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (hocc hγ)
    obtain ⟨hgT, hgγ, hgS⟩ := Finset.mem_filter.mp hg
    have hgn : g ≤ n := (mem_lastWindow.mp hgT).1.trans hT₁
    have hlabel : ((n - g : ℕ) : ZMod 9) = α + β := by
      rw [Nat.cast_sub hgn, hgγ, ← hb, add_sub_cancel_right]
    have hgT' := (mem_lastWindow.mp hgT).1
    have hnG := mem_of_halfFull_windowFibers hxS hx (by norm_num) h9 hf hlabel
      (show T 1 + T 1 < n - g + x by omega)
    exact hnS (by simpa [Nat.sub_add_cancel hgn] using S.add_mem hnG hgS)
  have hconstant {i : Fin 3} {α : ZMod 9} (hα : α ∈ A i)
      (hdiag : nineDiagonal i α (n : ZMod 9)) (hf : φ < 2 * F i α) : False := by
    rcases hdiag with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hpair h (by omega)
    · exact htriple h (by omega) hα
  rcases hhit with ⟨α, hα, β, hβ, hne, hb⟩ | ⟨α, hα, β, hβ, γ, hγ, hne, hb⟩ |
    ⟨i, j, α, β, hα, hβ, hne, hdiag₁, hdiag₂⟩
  · exact hpair hb (hsize hα hβ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)))
  · by_cases hEq : α = β
    · have hαγ : α ≠ γ := fun h => hne ⟨hEq, h⟩
      exact htriple (α := α) (β := γ) (γ := β) (by rw [← hb]; abel)
        (hsize hα hγ (fun h => hαγ (eq_of_heq (Sigma.mk.inj h).2))) hβ
    · exact htriple hb (hsize hα hβ (fun h => hEq (eq_of_heq (Sigma.mk.inj h).2))) hγ
  · have hp := hsize hα hβ hne
    by_cases hf : φ < 2 * F i α
    · exact hconstant hα hdiag₁ hf
    · exact hconstant hβ hdiag₂ (by omega)

end Erdos361.Row6
