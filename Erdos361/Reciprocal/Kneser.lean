module

public import Mathlib.Algebra.Pointwise.Stabilizer
import MiscYD.AddCombi.Kneser.Kneser

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The finite set of periods of `S` under translation. -/
def stabilizerFinset (S : Finset G) : Finset G :=
  Finset.univ.filter (· ∈ AddAction.stabilizer G S)

@[simp] theorem mem_stabilizerFinset {S : Finset G} {x : G} :
    x ∈ stabilizerFinset S ↔ x ∈ AddAction.stabilizer G S := by
  simp [stabilizerFinset]

/-- Kneser's addition theorem for nonempty finite subsets of a finite abelian group. -/
theorem add_kneser {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty) :
    let H := stabilizerFinset (S + T)
    (S + H).card + (T + H).card ≤ (S + T).card + H.card := by
  have hH : stabilizerFinset (S + T) = (S + T).addStab := by
    ext x
    rw [mem_stabilizerFinset, AddAction.mem_stabilizer_iff, Finset.mem_addStab (hS.add hT)]
  dsimp only
  rw [hH]
  exact Finset.add_kneser S T

end Erdos361.Reciprocal
