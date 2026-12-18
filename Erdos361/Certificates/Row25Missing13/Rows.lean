module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Width inequalities for the row-25 four-full-slot comparison

The cutoff `s` of row 25 satisfies `41/180 ≤ s ≤ 47/200`. The mass at each label is in units
of `n/e`, and the mass bound is `e * bound s`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The lower bound on the least-element scale used for all row-25 lift applications. -/
noncomputable def minimum : ℝ := 1 / 40

/-- The row-25 bound `(3s - 1/4)/13` on the normalized prefix mass at cutoff `s`. -/
noncomputable def bound (s : ℝ) : ℝ := 3 / 13 * s - 1 / 52

/-- An affine function of the cutoff that is nonnegative at both ends of the row is
nonnegative on the whole row. -/
theorem nonneg_of_ends {p q s : ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (h₀ : 0 ≤ p + q * (41 / 180)) (h₁ : 0 ≤ p + q * (47 / 200)) : 0 ≤ p + q * s := by
  rcases le_total 0 q with hq | hq
  · linarith [mul_le_mul_of_nonneg_left hlo hq]
  · linarith [mul_le_mul_of_nonpos_left hhi hq]

/-- The hypotheses on the widths of a bounded cyclic quotient at cutoff `s`. -/
structure WidthsHold {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : ℝ) (A : Finset G) (b : G) (a : ℝ) (w : G → ℝ) : Prop where
  /-- Widths are nonnegative. -/
  nonneg : ∀ r, 0 ≤ w r
  /-- An unoccupied label has zero width. -/
  offSupport : ∀ r, r ∉ A → w r = 0
  /-- Site counting above the least positive element. -/
  site : ∀ r ∈ A, w r ≤ s - a
  /-- Translation by a first representative. -/
  translation : ∀ x ∈ A, ∀ y ∈ A, w x + w y - w (x + y) ≤ s
  /-- Either the initial pair is light, or the target word obeys the tail bound. -/
  disjunction : ∀ x ∈ A, ∀ y ∈ A, ∀ rest : List G, (∀ r ∈ rest, r ∈ A) →
    x + y + rest.sum = b → w x + w y ≤ s + a ∨
      w x + w y + (rest.map w).sum ≤ (rest.length + 2 : ℕ) * s - 1

/-- Relabeling by an additive equivalence preserves the width rows. -/
theorem WidthsHold.image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {s : ℝ} {A : Finset G} {b : G} {a : ℝ} {w : G → ℝ}
    (hw : WidthsHold s A b a w) (f : G ≃+ H) :
    WidthsHold s (A.image f) (f b) a (fun x => w (f.symm x)) := by
  have mem_image (r : H) : r ∈ A.image f ↔ f.symm r ∈ A := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨f.symm r, h, f.apply_symm_apply r⟩
  refine ⟨fun r => hw.nonneg _, fun r hr => hw.offSupport _ (fun h => hr ((mem_image r).mpr h)),
    fun r hr => hw.site _ ((mem_image r).mp hr), ?_, ?_⟩
  · intro x hx y hy
    simpa only [map_add] using hw.translation _ ((mem_image _).mp hx) _ ((mem_image _).mp hy)
  · intro x hx y hy rest hr hsum
    have hm (r : G) (h : r ∈ rest.map f.symm) : r ∈ A := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact (mem_image t).mp (hr t ht)
    have hs : f.symm x + f.symm y + (rest.map f.symm).sum = b := by
      have hh := congrArg f.symm hsum
      simpa only [map_add, map_list_sum, AddEquiv.symm_apply_apply] using hh
    simpa only [List.length_map, List.map_map, Function.comp_def] using
      hw.disjunction _ ((mem_image _).mp hx) _ ((mem_image _).mp hy) _ hm hs

end Erdos361.Certificates.Row25Missing13
