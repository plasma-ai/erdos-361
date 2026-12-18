module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-!
# Lifting zero-sum tuples to layered cycles

The successive differences of a cyclic vertex tuple sum to zero. Fixing its
initial vertex makes the correspondence with zero-sum tuples bijective.
-/

@[expose] public section

namespace Erdos361

open Fin.NatCast

variable {k : ℕ} [NeZero k] {G : Type*} [AddCommGroup G]

/-- Differences on the edges from each layer to the next, including the closing edge. -/
def cycleLabels (v : Fin k → G) (i : Fin k) : G := v (i + 1) - v i

/-- Vertices obtained by starting at `a` and adding the preceding labels in order. -/
def cycleVertices (a : G) (x : Fin k → G) (i : Fin k) : G :=
  a + ∑ j ∈ Finset.range i.val, x (j : Fin k)

@[simp] theorem cycleVertices_zero (a : G) (x : Fin k → G) : cycleVertices a x 0 = a := by
  simp [cycleVertices]

private theorem sum_range_cycleLabels (v : Fin k → G) (m : ℕ) :
    ∑ j ∈ Finset.range m, cycleLabels v (j : Fin k) = v (m : Fin k) - v 0 := by
  simpa [cycleLabels] using Finset.sum_range_sub (fun j : ℕ => v (j : Fin k)) m

@[simp] theorem sum_cycleLabels (v : Fin k → G) : ∑ i, cycleLabels v i = 0 := by
  have h := Fin.sum_univ_eq_sum_range (fun j : ℕ => cycleLabels v (j : Fin k)) k
  simpa [sum_range_cycleLabels] using h

@[simp] theorem cycleVertices_cycleLabels (v : Fin k → G) :
    cycleVertices (v 0) (cycleLabels v) = v := by
  funext i
  simp [cycleVertices, sum_range_cycleLabels]

/-- A zero total ensures that the last edge returns to the initial vertex. -/
theorem cycleLabels_cycleVertices (a : G) (x : Fin k → G) (hx : ∑ i, x i = 0) :
    cycleLabels (cycleVertices a x) = x := by
  funext i
  by_cases hlt : i.val + 1 < k
  · simp [cycleLabels, cycleVertices, Fin.val_add_one_of_lt' hlt, Finset.sum_range_succ]
  · have hlast : i.val + 1 = k := by have := i.isLt; omega
    have hzero : i + 1 = 0 := by
      calc
        i + 1 = ((i.val + 1 : ℕ) : Fin k) := by simp
        _ = 0 := by rw [hlast]; simp
    have hsum : ∑ j ∈ Finset.range (i.val + 1), x (j : Fin k) = 0 := by
      rw [hlast, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => x (j : Fin k))]
      simpa using hx
    simp only [Finset.sum_range_succ, Fin.cast_val_eq_self] at hsum
    rw [cycleLabels, hzero, cycleVertices_zero, cycleVertices]
    rw [eq_neg_of_add_eq_zero_left hsum]
    abel

/-- Recording the initial vertex distinguishes all lifts of a fixed zero-sum tuple. -/
def cycleLiftEquiv : (Fin k → G) ≃ G × {x : Fin k → G // ∑ i, x i = 0} where
  toFun v := ⟨v 0, cycleLabels v, sum_cycleLabels v⟩
  invFun p := cycleVertices p.1 p.2.val
  left_inv := cycleVertices_cycleLabels
  right_inv p := Prod.ext (cycleVertices_zero ..) (Subtype.ext (cycleLabels_cycleVertices _ _ p.2.property))

/-- Each admissible zero-sum label tuple has one lift per possible starting vertex. -/
theorem card_cycleLabel_lifts (P : (Fin k → G) → Prop) :
    Nat.card {v : Fin k → G // P (cycleLabels v)} =
      Nat.card G * Nat.card {x : Fin k → G // (∑ i, x i = 0) ∧ P x} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (cycleLiftEquiv.subtypeEquiv (q := fun z => P z.2.val) (fun _ => Iff.rfl)).trans ?_
  exact {
    toFun := fun z => (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
    invFun := fun z => ⟨(z.1, ⟨z.2.1, z.2.2.1⟩), z.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Erdos361
