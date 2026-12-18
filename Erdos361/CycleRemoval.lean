module

public import Erdos361.CycleRemovalStatement
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Erdos361.LayerCycleCounting
import Erdos361.LayeredGraph
import Erdos361.LayerDeletion
import Erdos361.SmallLayerCells
import Erdos361.CycleRemovalCleaning
import Erdos361.CycleBudget
import Erdos361.CycleThreshold

/-!
# Removal of directed cycles in labelled layers

Clean the irregular and sparse cell pairs and the vertices in small layer
intersections. A surviving cycle determines dense regular cell pairs, each
meeting its prescribed layer in the required proportion. The counting lemma
then gives too many assignments for the hypothesized cycle count.
-/

public section

namespace Erdos361

open Finset

/-- A numerical upper bound on the regularity partition size gives a cycle
removal threshold once it satisfies the small-graph and counting estimates. -/
theorem layered_cycle_removal_of_bounds {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {η e t ρ δ : ℝ} {l b : ℕ} (he : 0 < e) (he1 : e ≤ 1 / 2) (ht : 0 < t)
    (hbudget : e * (k : ℝ)^2 + 2 * t * k ≤ η)
    (hρ : 0 < ρ) (hρbudget : ρ ≤ e / 8)
    (hfactor : 0 < (e / 4)^k * t^k - k * ρ)
    (hlower : 4 / e ≤ (l : ℝ)) (hupper : SzemerediRegularity.bound ρ l ≤ b)
    (hsmall : ∀ n : ℕ, n ≤ l → δ * (n : ℝ)^k ≤ 1)
    (hlarge : ∀ n : ℕ, δ * (n : ℝ)^k ≤
      ((e / 4)^k * t^k - k * ρ) * ((n : ℝ) / (2 * (b+1)))^k)
    (V : Type*) [Fintype V] : LayeredCycleRemovalAt k V δ η := by
  classical
  intro edges hcount
  have hη : 0 ≤ η := (by positivity : 0 ≤ e * (k : ℝ)^2 + 2 * t * k).trans hbudget
  have hN : Fintype.card V ≤ Fintype.card (Fin k × V) :=
    Fintype.card_le_of_injective (Prod.mk (0 : Fin k)) (Prod.mk_right_injective _)
  by_cases hl : l ≤ Fintype.card (Fin k × V)
  swap
  · have hlt : ((layeredCycles edges).card : ℝ) < 1 :=
      hcount.trans_le (hsmall _ (by omega))
    have hzero : (layeredCycles edges).card = 0 := by
      have : (layeredCycles edges).card < 1 := by exact_mod_cast hlt
      omega
    exact ⟨fun _ => ∅, fun _ => by simp; positivity,
      fun _ hv => by simp [card_eq_zero.mp hzero] at hv⟩
  have hlpos : 0 < l := Nat.cast_pos.mp ((div_pos (by norm_num : (0 : ℝ) < 4) he).trans_le hlower)
  have : Nonempty (Fin k × V) := Fintype.card_pos_iff.mp (hlpos.trans_le hl)
  let G := layeredGraph hk edges
  obtain ⟨P, heq, _, hPb, _, hsub, hlost⟩ := CycleRemoval.exists_fixed_density_cleaning G
    ρ (e / 4) e l hρ (by positivity) he hlower hl
  let H := G.regularityReduced P ρ (e / 4)
  apply layered_removal_of_clean edges (layeredEdgeLoss edges H) (fun i => smallLayerCells P i t)
    hbudget
  · intro i
    have hn := card_layeredEdgeLoss_le hk edges H i
    rw [card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hsub)] at hn
    have hR := Nat.cast_le (α := ℝ).mpr hn
    rw [Nat.cast_sub (card_le_card (SimpleGraph.edgeFinset_mono hsub))] at hR
    calc
      _ ≤ _ := hR
      _ ≤ (2 * ρ + 2 * (e / 4) + e / 4) * (Fintype.card (Fin k × V) : ℝ)^2 := hlost.le
      _ ≤ e * ((k : ℝ) * Fintype.card V)^2 := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith
  · intro i
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      card_smallLayerCells_le P i ht.le
  · intro v hv hsurvive hgood
    let S (i : Fin k) := P.part (i, v i)
    let U (i : Fin k) := (univ.filter fun x : V => (i, x) ∈ S i).map
      (⟨Prod.mk i, Prod.mk_right_injective i⟩ : V ↪ Fin k × V)
    have hmem (i : Fin k) : S i ∈ P.parts := P.part_mem.mpr (mem_univ _)
    have hUS (i : Fin k) : U i ⊆ S i := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
      exact (mem_filter.mp hx).2
    have hlayer (i : Fin k) (p : Fin k × V) (hp : p ∈ U i) : p.1 = i := by
      obtain ⟨x, _, rfl⟩ := mem_map.mp hp
      rfl
    have hsize (i : Fin k) : t * (S i).card ≤ (U i).card := by
      simpa only [U, card_map] using le_layerFiber_of_not_mem_small P i t (hmem i)
        (P.mem_part (mem_univ _)) (hgood i)
    have hpair (i : Fin k) : G.IsUniform ρ (S i) (S (i+1)) ∧
        e / 4 ≤ (G.edgeDensity (S i) (S (i+1)) : ℝ) := by
      have ha : H.Adj (i, v i) (i + 1, v (i + 1)) := by
        by_contra h
        exact hsurvive i ((mem_layeredEdgeLoss ..).mpr ⟨(mem_layeredCycles ..).mp hv i, h⟩)
      obtain ⟨_, X, hX, Y, hY, hx, hy, _, hreg, hd⟩ := ha
      simpa only [S, P.part_eq_of_mem hX hx, P.part_eq_of_mem hY hy] using And.intro hreg hd
    have hmany := layeredCycles_regular_lower hk edges G S U (d := e/4) (τ := t) (ε := ρ)
      (by positivity) (by linarith) ht.le hρ.le
      (fun i x y => (layeredGraph_adj_next hk edges i x y).mp) hUS hlayer hsize
      (fun i => (hpair i).1) (fun i => (hpair i).2)
    have hc (i : Fin k) : (Fintype.card V : ℝ) / (2 * (b+1)) ≤ (S i).card := by
      have hb := CycleRemoval.card_part_lower (M := b+1) heq (hPb.trans (hupper.trans (Nat.le_succ b))) (hmem i)
      apply le_trans _ (by simpa only [Nat.cast_add, Nat.cast_one] using hb)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity)
    have hp : ((Fintype.card V : ℝ) / (2 * (b+1)))^k ≤ ∏ i, ((S i).card : ℝ) := by
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun _ _ => by positivity : ∀ i ∈ univ,
          0 ≤ (fun _ : Fin k => (Fintype.card V : ℝ) / (2*(b+1))) i) (fun i _ => hc i))
    exact hcount.not_ge ((hlarge _).trans ((mul_le_mul_of_nonneg_left hp hfactor.le).trans hmany))

/-- For every fixed length at least three, few part-respecting cycles in
`k` directed layers can be destroyed by removing few ordered pairs per layer.
The density threshold is independent of the finite vertex type. -/
theorem layered_cycle_removal {k : ℕ} [NeZero k] (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type*) [Fintype V], LayeredCycleRemovalAt k V δ η := by
  classical
  obtain ⟨e, t, he, ht, he1, _, hbudget⟩ := cycle_budget_parameters (k := k) (by omega) hη
  obtain ⟨ρ, hρ, hρbudget, hfactor⟩ := exists_cycle_uniformity (k := k) (by omega) he ht
  let l := ⌈4 / e⌉₊
  let b := SzemerediRegularity.bound ρ l
  obtain ⟨δ, hδ, hsmall, hlarge⟩ := exists_cycle_threshold k l b hfactor
  refine ⟨δ, hδ, ?_⟩
  intro V inst
  exact layered_cycle_removal_of_bounds hk he he1 ht hbudget hρ hρbudget hfactor
    (Nat.le_ceil _) le_rfl hsmall hlarge V

end Erdos361
