module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Erdos361

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Assign one vertex from each part so that every prescribed edge occurs. -/
def patternAssignments (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ι → Finset V) (E : Finset (ι × ι)) : Finset (ι → V) :=
  Finset.univ.filter fun x => (∀ i, x i ∈ U i) ∧ ∀ e ∈ E, G.Adj (x e.1) (x e.2)

omit [DecidableEq V] in
private theorem restricted_sum_eq_card (S : ι → Finset V) (P : (ι → V) → Prop)
    [DecidablePred P] (h : ∀ x, P x → ∀ i, x i ∈ S i) :
    (∑ x : (i : ι) → ↥(S i), if P (fun i => (x i : V)) then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  rw [Finset.sum_boole, Nat.cast_inj]
  apply Finset.card_bij (fun x _ i => (x i : V))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy heq
    exact funext fun i => Subtype.ext (congrFun heq i)
  · intro y hy
    have hP := (Finset.mem_filter.mp hy).2
    exact ⟨fun i => ⟨y i, h y hP i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩

/-- Counting the assignments in the whole vertex type gives the same result
as summing their indicator over the product of larger cells. -/
theorem patternAssignments_card_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : ι → Finset V) (E : Finset (ι × ι)) (hUS : ∀ i, U i ⊆ S i) :
    ((patternAssignments G U E).card : ℝ) = ∑ x : (i : ι) → ↥(S i),
      if (∀ i, (x i : V) ∈ U i) ∧ ∀ e ∈ E, G.Adj (x e.1) (x e.2) then 1 else 0 := by
  symm
  apply restricted_sum_eq_card S (fun x => (∀ i, x i ∈ U i) ∧ ∀ e ∈ E, G.Adj (x e.1) (x e.2))
  exact fun _ hx i => hUS i (hx.1 i)

/-- With no edge restrictions, the assignment count is the product of the
numbers of available vertices in the parts. -/
theorem sum_restricted_assignments (S U : ι → Finset V) (hUS : ∀ i, U i ⊆ S i) :
    (∑ x : (i : ι) → ↥(S i), if ∀ i, (x i : V) ∈ U i then (1 : ℝ) else 0) =
      ∏ i, ((U i).card : ℝ) := by
  rw [restricted_sum_eq_card S (fun x => ∀ i, x i ∈ U i) (fun _ hx i => hUS i (hx i))]
  have h : (Finset.univ.filter (fun x : ι → V => ∀ i, x i ∈ U i)) = Fintype.piFinset U := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Nat.cast_prod]

end Erdos361
