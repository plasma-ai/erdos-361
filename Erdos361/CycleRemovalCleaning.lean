/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
Adapted from Mathlib's triangle-removal proof and the Erdős 1017 formalization.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.CastCard

/-!
# Regularity cleanup for labelled cycle removal

The edge-loss estimate follows the proof in
`Erdos1017.IntegerTransfer.FixedDensityCleaning`. The part-size estimate
adapts Mathlib's triangle-removal proof by Yaël Dillies and Bhavik Mehta.
-/

@[expose] public section

noncomputable section

namespace Erdos361.CycleRemoval

open Finset Fintype Nat SzemerediRegularity

variable {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A removed edge lies in an irregular pair, within a part, or in a sparse pair. -/
theorem unreduced_edges_subset (P : Finpartition (univ : Finset V)) (η d : ℝ) :
    (univ ×ˢ univ).filter (fun (x, y) =>
      G.Adj x y ∧ ¬(G.regularityReduced P η d).Adj x y) ⊆
      (P.nonUniforms G η).biUnion (fun (U, W) => U ×ˢ W) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion fun (U, W) => G.interedges U W := by
  rintro ⟨x, y⟩
  simp only [mem_filter, SimpleGraph.regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs,
    SimpleGraph.mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨W, hW, hy⟩ := P.exists_mem hy
  obtain rfl | hUW := eq_or_ne U W
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases hreg : G.IsUniform η U W
  · exact Or.inr <| Or.inr ⟨U, W, hU, hW, hUW,
      h' _ hU _ hW hx hy hUW hreg, hx, hy, h⟩
  · exact Or.inl ⟨U, W, hU, hW, hUW, hreg, hx, hy⟩

/-- The regularity error and the retained density threshold can be chosen
independently. The three terms account for irregular, sparse and internal edges.
The edge decomposition is the one in Mathlib's triangle-removal proof. -/
theorem reduced_edge_loss [Nonempty V] (P : Finpartition (univ : Finset V))
    {η d τ : ℝ} (hη : 0 < η) (hd : 0 < d) (hτ : 0 < τ)
    (hP : P.IsEquipartition) (hPreg : P.IsUniform G η)
    (hparts : 4 / τ ≤ (P.parts.card : ℝ)) :
    (G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card <
      (2 * η + 2 * d + τ / 4) * (Fintype.card V : ℝ) ^ 2 := by
  let A := (P.nonUniforms G η).biUnion fun (U, W) => U ×ˢ W
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G d).biUnion fun (U, W) => G.interedges U W
  have hcount :
      2 * ((G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card) <
        (4 * η + τ / 2 + 4 * d) * (Fintype.card V : ℝ) ^ 2 := by
    calc
      _ = (((univ ×ˢ univ).filter fun (x, y) =>
          G.Adj x y ∧ ¬(G.regularityReduced P η d).Adj x y).card : ℝ) := by
        rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
        · norm_cast
          rw [SimpleGraph.two_mul_card_edgeFinset, SimpleGraph.two_mul_card_edgeFinset]
        · gcongr with xy _
          exact fun hxy => SimpleGraph.regularityReduced_le hxy
      _ ≤ (A ∪ B ∪ C).card := by
        gcongr
        exact unreduced_edges_subset G P η d
      _ ≤ (A ∪ B).card + C.card := by exact_mod_cast card_union_le (A ∪ B) C
      _ ≤ (A.card : ℝ) + B.card + C.card := by
        gcongr
        exact_mod_cast card_union_le A B
      _ < 4 * η * Fintype.card V ^ 2 + B.card + C.card := by
        gcongr
        exact hP.sum_nonUniforms_lt univ_nonempty hη hPreg
      _ ≤ 4 * η * Fintype.card V ^ 2 + τ / 2 * Fintype.card V ^ 2 +
          4 * d * Fintype.card V ^ 2 := by
        gcongr
        · exact hP.card_biUnion_offDiag_le hτ hparts
        · exact hP.card_interedges_sparsePairs_le (G := G) hd.le
      _ = _ := by ring
  nlinarith

/-- A bounded equitable partition and actual cleaned graph, with regularity
chosen before any lower bound on the eventual sampled edge densities. -/
theorem exists_fixed_density_cleaning [Nonempty V] (η d τ : ℝ) (l : ℕ)
    (hη : 0 < η) (hd : 0 < d) (hτ : 0 < τ)
    (hl : 4 / τ ≤ (l : ℝ)) (hn : l ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V),
      P.IsEquipartition ∧ l ≤ P.parts.card ∧
      P.parts.card ≤ SzemerediRegularity.bound η l ∧ P.IsUniform G η ∧
      G.regularityReduced P η d ≤ G ∧
      (G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card <
        (2 * η + 2 * d + τ / 4) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨P, hPeq, hlP, hPbound, hPuniform⟩ := szemeredi_regularity G hη hn
  refine ⟨P, hPeq, hlP, hPbound, hPuniform, SimpleGraph.regularityReduced_le, ?_⟩
  exact reduced_edge_loss G P hη hd hτ hPeq hPuniform
    (hl.trans (by exact_mod_cast hlP))

private lemma aux {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by
  rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
    mod_add_div n k, add_comm, add_lt_add_iff_right]
  apply (mod_lt n hk).trans_le
  simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn)

/-- Every part in an equipartition with at most M parts has size at least N/(2M). -/
theorem card_part_lower {P : Finpartition (univ : Finset V)} {M : ℕ} {s : Finset V}
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ M)
    (hX : s ∈ P.parts) : card V / (2 * M : ℝ) ≤ #s := by
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero]
  have := Finset.Nonempty.card_pos ⟨_, hX⟩
  calc
    _ ≤ card V / (2 * #P.parts : ℝ) := by gcongr
    _ ≤ ↑(card V / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 <| mod_cast (aux ‹_› P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hP₁.average_le_card_part hX

end Erdos361.CycleRemoval
