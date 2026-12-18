module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos361

open Finset

/-- Vertices in layer `i` whose regularity cell has too small a share of that layer. -/
noncomputable def smallLayerCells {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V] (P : Finpartition (univ : Finset (ι × V))) (i : ι) (τ : ℝ) : Finset V := by
  classical
  exact P.parts.biUnion fun s =>
    let fiber := univ.filter fun x : V => (i, x) ∈ s
    if (fiber.card : ℝ) < τ * s.card then fiber else ∅

/-- The loss of vertices in one layer is bounded by its threshold times the
size of the whole layered graph, independently of the number of cells. -/
theorem card_smallLayerCells_le {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V] (P : Finpartition (univ : Finset (ι × V))) (i : ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((smallLayerCells P i τ).card : ℝ) ≤ τ * Fintype.card (ι × V) := by
  classical
  let bad (s : Finset (ι × V)) : Finset V :=
    let fiber := univ.filter fun x : V => (i, x) ∈ s
    if (fiber.card : ℝ) < τ * s.card then fiber else ∅
  have hbound (s : Finset (ι × V)) : ((bad s).card : ℝ) ≤ τ * s.card := by
    dsimp [bad]
    split
    · exact le_of_lt ‹_›
    · simp only [card_empty, Nat.cast_zero]; positivity
  calc
    ((smallLayerCells P i τ).card : ℝ) ≤ ∑ s ∈ P.parts, ((bad s).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := P.parts) (t := bad))
    _ ≤ ∑ s ∈ P.parts, τ * s.card := sum_le_sum fun s _ => hbound s
    _ = τ * Fintype.card (ι × V) := by
      rw [← mul_sum]
      congr 1
      exact_mod_cast (P.sum_card_parts.trans card_univ)

/-- A retained vertex lies in a regularity cell with enough vertices of its own layer. -/
theorem le_layerFiber_of_not_mem_small {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] [DecidableEq V] (P : Finpartition (univ : Finset (ι × V))) (i : ι) (τ : ℝ) {x : V}
    {s : Finset (ι × V)} (hs : s ∈ P.parts) (hx : (i, x) ∈ s)
    (hgood : x ∉ smallLayerCells P i τ) :
    τ * s.card ≤ ((univ.filter (fun y : V => (i, y) ∈ s)).card : ℝ) := by
  classical
  by_contra! h
  apply hgood
  exact mem_biUnion.mpr ⟨s, hs, by simpa [h] using hx⟩

end Erdos361
