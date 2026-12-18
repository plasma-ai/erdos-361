module

public import Erdos361.UpperBound.Outer.Kneser
import Erdos361.Exact.RigidZeroFiber
import Mathlib.Tactic.Ring

/-!
# The central pair at index 2k+2

A nearly full pair of rows at this index occupies four cosets in total.
If the larger row meets three cosets, its k-fold sum covers the mixed
sum. Otherwise the two rows meet the same two cosets, and the 2k-fold
sum of the smaller row covers the mixed sum. One more summand then
reaches every residue.
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset subFin)

namespace Erdos361.Reciprocal

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem copies_eq_nsmul (X : Finset G) (k : ℕ) :
    sumFinset (fun _ : Fin k => X) = k • X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumFinset (fun _ : Fin k => X) + X = (k + 1) • X
    rw [ih, add_nsmul, one_nsmul]

private theorem subset_sat (H : AddSubgroup G) (X : Finset G) :
    X ⊆ X + subFin H :=
  fun z hz => Finset.mem_add.mpr ⟨z, hz, 0, OpenMathAgents.zero_mem_subFin H, add_zero z⟩

private theorem subFin_add (H : AddSubgroup G) :
    subFin H + subFin H = subFin H := by
  apply Finset.Subset.antisymm _ (subset_sat H _)
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  simp only [OpenMathAgents.mem_subFin] at *
  exact H.add_mem hx hy

/-- Two summands already absorb the subgroup, so every longer sum does too. -/
private theorem copies_sat {H : AddSubgroup G} {X : Finset G} {k : ℕ} (hk : 2 ≤ k)
    (h : X + X + subFin H = X + X) : k • (X + subFin H) = k • X := by
  have hsub (j : ℕ) : (j + 1) • subFin H = subFin H := by
    induction j with
    | zero => rw [zero_add, one_nsmul]
    | succ j ih => rw [succ_nsmul, ih, subFin_add]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [nsmul_add, hsub (l + 1), add_nsmul X l 2, two_nsmul, add_assoc, h]

private theorem mem_of_card {U V : Finset G} {n : G}
    (h : Fintype.card G < U.card + V.card) : n ∈ U + V := by
  have ht : (Finset.univ : Finset G).card < U.card + (V.image (n - ·)).card := by
    rw [Finset.card_univ, Finset.card_image_of_injective _ sub_right_injective]
    exact h
  obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) ht
  obtain ⟨hzU, hzV⟩ := Finset.mem_inter.mp hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hzV
  exact Finset.mem_add.mpr ⟨_, hzU, v, hv, sub_add_cancel n v⟩

/-- The index 2k+2 case cannot have fewer than half a coset of holes
between the two central rows. -/
theorem zero_central {k : ℕ} {H : AddSubgroup G} {U V D : Finset G} {n : G}
    (hk : 2 ≤ k) (hi : H.index = 2 * k + 2) (_hu : (0 : G) ∈ U)
    (huv : U ⊆ V) (hvd : V ⊆ D) (hadd : U + V ⊆ D)
    (hm : (sumFinset (fun _ : Fin (k - 1) => D) + U + V).card ≥ (2 * k + 1) * Nat.card H)
    (hul : (U + V + subFin H).card ≥ 3 * Nat.card H)
    (hd : (D + subFin H).card = 3 * Nat.card H)
    (hc : (U + subFin H).card + (V + subFin H).card = 4 * Nat.card H)
    (hh : 2 * ((U + subFin H).card + (V + subFin H).card) <
      2 * (U.card + V.card) + Nat.card H)
    (hnu : n ∉ sumFinset (fun _ : Fin (2 * k + 1) => U))
    (hnv : n ∉ sumFinset (fun _ : Fin (k + 1) => V)) : False := by
  classical
  have horder : Fintype.card G = (2 * k + 1) * Nat.card H + Nat.card H := by
    rw [← Nat.card_eq_fintype_card, ← H.card_mul_index, hi]
    ring
  have hmix : (2 * k + 1) * Nat.card H ≤ (k • D).card := by
    apply hm.trans
    apply Finset.card_le_card
    rw [copies_eq_nsmul, add_assoc, show k • D = (k - 1) • D + D by
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    exact Finset.add_subset_add le_rfl hadd
  have hU := Finset.card_le_card (subset_sat H U)
  have hV := Finset.card_le_card (subset_sat H V)
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [copies_eq_nsmul, succ_nsmul] at hnu hnv
  rcases lt_or_ge (U + subFin H).card (V + subFin H).card with hlt | hle
  · -- The larger row meets three cosets, and its double sum is saturated.
    have hV3 : 3 * Nat.card H ≤ (V + subFin H).card := by
      have hcard : (subFin H).card = Nat.card H := by
        simp only [OpenMathAgents.subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
      obtain ⟨j, hj⟩ : ∃ j, (V + subFin H).card = j * Nat.card H :=
        ⟨_, hcard ▸ OpenMathAgents.card_add_subFin V H⟩
      rw [hj]
      apply Nat.mul_le_mul_right
      by_contra! hj'
      have := Nat.mul_le_mul_right (Nat.card H) (by omega : j ≤ 2)
      omega
    have heq : V + subFin H = D + subFin H :=
      Finset.eq_of_subset_of_card_le (Finset.add_subset_add hvd le_rfl) (hd ▸ hV3)
    have hsat : V + V + subFin H = V + V := rigid_zero_fiber (by omega)
    have hsub : k • D ⊆ k • V := by
      rw [← copies_sat hk hsat]
      exact Finset.nsmul_subset_nsmul_left (heq.symm ▸ subset_sat H D : D ⊆ V + subFin H)
    apply hnv
    apply mem_of_card
    have := hmix.trans (Finset.card_le_card hsub)
    omega
  · -- Both rows meet the same cosets and their sum fills the three cosets.
    have heq : U + subFin H = V + subFin H :=
      Finset.eq_of_subset_of_card_le (Finset.add_subset_add huv le_rfl) hle
    have hsat : U + U + subFin H = U + U := rigid_zero_fiber (by omega)
    have hUV : U + V + subFin H = D + subFin H :=
      Finset.eq_of_subset_of_card_le (Finset.add_subset_add hadd le_rfl) (hd ▸ hul)
    rw [add_assoc, ← heq, ← add_assoc, hsat] at hUV
    have hsub : k • D ⊆ (2 * k) • U := by
      rw [mul_nsmul, two_nsmul, hUV]
      exact Finset.nsmul_subset_nsmul_left (subset_sat H D)
    apply hnu
    apply mem_of_card
    have := hmix.trans (Finset.card_le_card hsub)
    omega

end Erdos361.Reciprocal
