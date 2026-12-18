module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Erdos361

/-- A directed cycle with one prescribed edge in each of the `k` layers. -/
noncomputable def layeredCycles {V : Type*} [Fintype V] {k : ℕ} [NeZero k]
    (edges : Fin k → Finset (V × V)) : Finset (Fin k → V) := by
  classical
  exact Finset.univ.filter (fun v => ∀ i, (v i, v (i + 1)) ∈ edges i)

@[simp] theorem mem_layeredCycles {V : Type*} [Fintype V] {k : ℕ} [NeZero k]
    (edges : Fin k → Finset (V × V)) (v : Fin k → V) :
    v ∈ layeredCycles edges ↔ ∀ i, (v i, v (i + 1)) ∈ edges i := by
  classical
  simp [layeredCycles]

/-- A cycle removal estimate at fixed tolerances. The dense graph has `k`
labelled layers of the same size. Deletions are measured in each layer. -/
def LayeredCycleRemovalAt (k : ℕ) [NeZero k] (V : Type*) [Fintype V] (δ η : ℝ) : Prop :=
  ∀ edges : Fin k → Finset (V × V),
    ((layeredCycles edges).card : ℝ) < δ * (Fintype.card V : ℝ) ^ k →
    ∃ D : Fin k → Finset (V × V),
      (∀ i, ((D i).card : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2) ∧
      ∀ v ∈ layeredCycles edges, ∃ i, (v i, v (i + 1)) ∈ D i

end Erdos361
