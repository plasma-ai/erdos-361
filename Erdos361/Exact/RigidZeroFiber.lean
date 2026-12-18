module

public import Erdos361.UpperBound.Outer.Kneser
import Mathlib.Tactic.Abel

/-!
# Filling sums of two occupied cosets

For any target in the sum of two cosets met by a set, there is one
candidate pair per subgroup element. Each missing point spoils at most
two of these choices.
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents

namespace Erdos361.Reciprocal

/-- Losing fewer than half a coset across all occupied cosets leaves
the double sumset invariant under translation by the subgroup. -/
theorem rigid_zero_fiber {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H : AddSubgroup G} {U : Finset G}
    (h : 2 * (U + subFin H).card < 2 * U.card + Nat.card H) :
    U + U + subFin H = U + U := by
  classical
  have hsub : U ⊆ U + subFin H :=
    fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_subFin H, add_zero x⟩
  let D := (U + subFin H) \ U
  have hsize : D.card + U.card = (U + subFin H).card := Finset.card_sdiff_add_card_eq_card hsub
  have hcard : (subFin H).card = Nat.card H := by
    simp only [subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨y, hy, c, hc, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    by_contra hmiss
    have hcover : subFin H ⊆ D.image (· - a) ∪ D.image (b + c - ·) := by
      intro t ht
      by_cases hat : a + t ∈ U
      · have hbt : b + (c - t) ∉ U := fun hbt => hmiss
          (Finset.mem_add.mpr ⟨_, hat, _, hbt, by abel⟩)
        have hct : c - t ∈ subFin H := (mem_subFin H _).mpr
          (H.sub_mem ((mem_subFin H _).mp hc) ((mem_subFin H _).mp ht))
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_, Finset.mem_sdiff.mpr ⟨Finset.add_mem_add hb hct, hbt⟩, by abel⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨_, Finset.mem_sdiff.mpr ⟨Finset.add_mem_add ha ht, hat⟩, by abel⟩)
    have hle : (subFin H).card ≤ D.card + D.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    omega
  · exact fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_subFin H, add_zero x⟩

end Erdos361.Reciprocal
