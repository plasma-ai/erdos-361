module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Width inequalities for the four-full-slot comparison

The cutoff is `7/30`. The mass at each label is in units of `n/e`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- A list image and a finset image have the same members. -/
theorem toFinset_map_image {G H : Type*} [DecidableEq G] [DecidableEq H]
    (xs : List G) (f : G → H) : (xs.map f).toFinset = xs.toFinset.image f := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]

/-- The row-0 cutoff. -/
noncomputable def cutoff : ℝ := 7 / 30

/-- The lower bound on the least-element scale used for all row-0 lift applications. -/
noncomputable def minimum : ℝ := 1 / 250

/-- The hypotheses on the widths of a bounded cyclic quotient. -/
structure WidthsHold {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (b : G) (a : ℝ) (w : G → ℝ) : Prop where
  /-- Widths are nonnegative. -/
  nonneg : ∀ r, 0 ≤ w r
  /-- An unoccupied label has zero width. -/
  offSupport : ∀ r, r ∉ A → w r = 0
  /-- Site counting above the least positive element. -/
  site : ∀ r ∈ A, w r ≤ cutoff - a
  /-- Translation by a first representative. -/
  translation : ∀ x ∈ A, ∀ y ∈ A, w x + w y - w (x + y) ≤ cutoff
  /-- Either the initial pair is light, or the target word obeys the tail bound. -/
  disjunction : ∀ x ∈ A, ∀ y ∈ A, ∀ rest : List G, (∀ r ∈ rest, r ∈ A) →
    x + y + rest.sum = b → w x + w y ≤ cutoff + a ∨
      w x + w y + (rest.map w).sum ≤ (rest.length + 2 : ℕ) * cutoff - 1

/-- Relabeling by an additive equivalence preserves the width rows. -/
theorem WidthsHold.image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {A : Finset G} {b : G} {a : ℝ} {w : G → ℝ}
    (hw : WidthsHold A b a w) (f : G ≃+ H) :
    WidthsHold (A.image f) (f b) a (fun x => w (f.symm x)) := by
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

end Erdos361.Certificates.Row0Missing13
