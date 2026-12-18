module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith

/-! # Hall width in an occupied residue support

An edge joins a pair of occupied labels whose sum is unoccupied. A bound on the sizes of
rectangles containing no edge gives a width bound by Hall's theorem. An explicit matching
gives the same rectangle bound by counting its matched vertices.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- An explicit matching on `D` bounds every rectangle having no edge. -/
theorem hallRect_card_le_of_matching {G : Type} [Add G] [DecidableEq G]
    {C D X Y : Finset G} {p : G → G} (hD : D ⊆ C) (hp : Set.InjOn p D)
    (hpC : ∀ x ∈ D, p x ∈ C) (hpedge : ∀ x ∈ D, x + p x ∉ C)
    (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C) :
    X.card + Y.card ≤ C.card + (C.card - D.card) := by
  let M := (X ∩ D).image p
  have hM : M ⊆ C := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hpC x (Finset.mem_inter.mp hx).2
  have hd : Disjoint M Y := by
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxX, hxD⟩ := Finset.mem_inter.mp hx
    exact hpedge x hxD (hXY (Finset.mem_add.mpr ⟨x, hxX, p x, hzY, rfl⟩))
  have hMcard : M.card = (X ∩ D).card := Finset.card_image_of_injOn
    (fun _ hx _ hy => hp (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)
  have hMY := Finset.card_le_card (Finset.union_subset hM hY)
  rw [Finset.card_union_of_disjoint hd, hMcard] at hMY
  have hXD := Finset.card_le_card (Finset.sdiff_subset_sdiff_left D hX)
  rw [Finset.card_sdiff_of_subset hD] at hXD
  have hXcard := Finset.card_sdiff_add_card_inter X D
  omega

/-- A rectangle cap `|C| + d` gives the Hall width bound, with `d` dummy vertices. -/
theorem hall_width {G : Type} [Add G] [DecidableEq G] {C : Finset G} {d : ℕ}
    {w : G → ℝ} {a s : ℝ} (ha : 2 * a ≤ s)
    (hcap : ∀ X Y : Finset G, X ⊆ C → Y ⊆ C → X + Y ⊆ C →
      X.card + Y.card ≤ C.card + d)
    (hw : ∀ i ∈ C, w i ≤ s - a) (hedge : ∀ i ∈ C, ∀ j ∈ C, i + j ∉ C → w i + w j ≤ s) :
    2 * ∑ i ∈ C, w i ≤ C.card * s + d * (s - 2 * a) := by
  classical
  let r (i : C) (j : C ⊕ Fin d) : Prop :=
    match j with
    | .inl j => (i : G) + (j : G) ∉ C
    | .inr _ => True
  have hHall : ∀ X : Finset C, X.card ≤ (Finset.univ.filter (fun j => ∃ i ∈ X, r i j)).card := by
    intro X
    by_cases hX : X.Nonempty
    · let N : Finset C := Finset.univ.filter (fun j => ∃ i ∈ X, (i : G) + (j : G) ∉ C)
      let Y : Finset C := Finset.univ \ N
      let inc : C ↪ G := Function.Embedding.subtype (· ∈ C)
      have hsubset (Z : Finset C) : Z.map inc ⊆ C := by
        intro z hz
        obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hz
        exact c.property
      have hXY : X.map inc + Y.map inc ⊆ C := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
        by_contra hmiss
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hmiss⟩)
      have hc := hcap _ _ (hsubset X) (hsubset Y) hXY
      rw [Finset.card_map, Finset.card_map] at hc
      have hY : Y.card + N.card = C.card := by
        rw [← Fintype.card_coe C, ← Finset.card_univ]
        exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      have hN : (Finset.univ.filter fun j => ∃ i ∈ X, r i j) = N.disjSum Finset.univ := by
        ext j
        cases j with
        | inl j => simp [N, r]
        | inr j =>
          simp only [Finset.inr_mem_disjSum, Finset.mem_univ, iff_true]
          obtain ⟨i, hi⟩ := hX
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, trivial⟩
      rw [hN, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hX]
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  let v : C ⊕ Fin d → ℝ := Sum.elim (fun j : C => w j) (fun _ => a)
  have hv (j : C ⊕ Fin d) : v j ≤ s - a := by
    cases j with
    | inl j => exact hw j j.property
    | inr j => change a ≤ s - a; linarith
  have hpair (i : C) : w i + v (f i) ≤ s := by
    have hi := hfr i
    cases hfi : f i with
    | inl j =>
      rw [hfi] at hi
      exact hedge i i.property j j.property hi
    | inr j =>
      change w i + a ≤ s
      linarith [hw i i.property]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun i _ => hpair i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    at hsum
  let I : Finset (C ⊕ Fin d) := Finset.univ.image f
  have hI : I.card = C.card := by
    simp [I, Finset.card_image_of_injective _ hf]
  have hrest : (Finset.univ \ I).card = d := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ I), hI, Fintype.card_sum]
  have hsumI : ∑ j ∈ I, v j = ∑ i : C, v (f i) := Finset.sum_image (fun _ _ _ _ h => hf h)
  have hsumRest : ∑ j ∈ Finset.univ \ I, v j ≤ d * (s - a) := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ \ I, (s - a) := Finset.sum_le_sum fun j _ => hv j
      _ = _ := by rw [Finset.sum_const, hrest, nsmul_eq_mul]
  have hsumAll : ∑ j : C ⊕ Fin d, v j = (∑ i : C, w i) + d * a := by
    simp [v, Fintype.sum_sum_type, nsmul_eq_mul]
  have hsplit := Finset.sum_sdiff (f := v) (Finset.subset_univ I)
  rw [hsumI, hsumAll] at hsplit
  have hattach : (∑ i : C, w i) = ∑ i ∈ C, w i := Finset.sum_attach C w
  rw [← hattach]
  linarith

end Erdos361.Row0
