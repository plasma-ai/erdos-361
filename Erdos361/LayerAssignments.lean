module

public import Erdos361.CycleRemovalStatement
public import Mathlib.Combinatorics.SimpleGraph.Basic

public section

namespace Erdos361

/-- Project graph assignments to their vertex coordinates. On assignments respecting the
prescribed layers this projection is injective, and consecutive edges give a directed cycle. -/
theorem card_le_layeredCycles_of_assignments {V : Type*} [Fintype V] {k : ℕ} [NeZero k]
    (edges : Fin k → Finset (V × V)) (G : SimpleGraph (Fin k × V))
    (S : Finset (Fin k → Fin k × V))
    (hnext : ∀ (i : Fin k) (x y : V), G.Adj (i, x) (i + 1, y) → (x, y) ∈ edges i)
    (hlayer : ∀ f ∈ S, ∀ i, (f i).1 = i)
    (hadj : ∀ f ∈ S, ∀ i, G.Adj (f i) (f (i + 1))) :
    S.card ≤ (layeredCycles edges).card := by
  apply Finset.card_le_card_of_injOn (fun f i => (f i).2)
  · intro f hf
    apply (mem_layeredCycles edges _).mpr
    intro i
    apply hnext
    have hcoord (j : Fin k) : (j, (f j).2) = f j := Prod.ext (hlayer f hf j).symm rfl
    simpa only [hcoord] using hadj f hf i
  · intro f hf g hg heq
    funext i
    exact Prod.ext ((hlayer f hf i).trans (hlayer g hg i).symm) (congrFun heq i)

end Erdos361
