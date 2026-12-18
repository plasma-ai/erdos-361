module

public import Erdos361.CycleRemovalStatement
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Basic

@[expose] public section

namespace Erdos361

variable {k : ℕ} [NeZero k] {V : Type*}

theorem next_layer_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have hi := i.isLt
  have hv := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
  split at hv <;> omega

theorem second_layer_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 + 1 ≠ i := by
  intro h
  have hi := i.isLt
  have hv := congrArg Fin.val h
  simp only [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
  split_ifs at hv <;> omega

/-- The simple graph obtained by placing each directed relation between two successive layers. -/
def layeredGraph (hk : 3 ≤ k) (edges : Fin k → Finset (V × V)) : SimpleGraph (Fin k × V) where
  Adj a b := (b.1 = a.1 + 1 ∧ (a.2, b.2) ∈ edges a.1) ∨
    (a.1 = b.1 + 1 ∧ (b.2, a.2) ∈ edges b.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => (next_layer_ne hk a.1) (h.elim And.left And.left).symm⟩

instance (hk : 3 ≤ k) (edges : Fin k → Finset (V × V)) [DecidableEq V] :
    DecidableRel (layeredGraph hk edges).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- For cycles of length at least three, an edge between consecutive layers has a unique direction. -/
@[simp] theorem layeredGraph_adj_next (hk : 3 ≤ k) (edges : Fin k → Finset (V × V))
    (i : Fin k) (x y : V) : (layeredGraph hk edges).Adj (i, x) (i + 1, y) ↔ (x, y) ∈ edges i := by
  change (i + 1 = i + 1 ∧ _) ∨ (i = i + 1 + 1 ∧ _) ↔ _
  simp [Ne.symm (second_layer_ne hk i)]

/-- The directed pairs whose corresponding edge was discarded in a given layer. -/
noncomputable def layeredEdgeLoss (edges : Fin k → Finset (V × V))
    (H : SimpleGraph (Fin k × V)) (i : Fin k) : Finset (V × V) := by
  classical
  exact (edges i).filter fun p => ¬ H.Adj (i, p.1) (i + 1, p.2)

@[simp] theorem mem_layeredEdgeLoss (edges : Fin k → Finset (V × V))
    (H : SimpleGraph (Fin k × V)) (i : Fin k) (p : V × V) :
    p ∈ layeredEdgeLoss edges H i ↔ p ∈ edges i ∧ ¬ H.Adj (i, p.1) (i + 1, p.2) := by
  classical
  simp [layeredEdgeLoss]

/-- Lost pairs inject into deleted undirected edges because the two layers differ. -/
theorem card_layeredEdgeLoss_le [Fintype V] [DecidableEq V] (hk : 3 ≤ k)
    (edges : Fin k → Finset (V × V)) (H : SimpleGraph (Fin k × V)) [DecidableRel H.Adj]
    (i : Fin k) : (layeredEdgeLoss edges H i).card ≤
      ((layeredGraph hk edges).edgeFinset \ H.edgeFinset).card := by
  classical
  let edge (p : V × V) : Sym2 (Fin k × V) := s((i, p.1), (i + 1, p.2))
  apply Finset.card_le_card_of_injOn edge
  · intro p hp
    obtain ⟨hpR, hpH⟩ := (mem_layeredEdgeLoss edges H i p).mp hp
    exact Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
      ((layeredGraph hk edges).mem_edgeSet.mpr ((layeredGraph_adj_next hk edges i _ _).mpr hpR)),
      fun h => hpH (H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h))⟩
  · intro p hp q hq heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Prod.ext (congrArg (fun a : Fin k × V => a.2) h.1)
        (congrArg (fun a : Fin k × V => a.2) h.2)
    · exact ((next_layer_ne hk i) (congrArg Prod.fst h.1).symm).elim

end Erdos361
