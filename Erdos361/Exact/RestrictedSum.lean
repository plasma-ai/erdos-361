module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Restricted sums in an interval with holes

This is the finite counting lemma in §4 of
[Davis's proof](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md).
The upper bound on the target only needs the sum of the smallest terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- An avoiding set occupies at most one slot for each possible larger
member of a complementary pair. The midpoint occupies its own slot. -/
theorem exists_distinct_pair {A : Finset ℕ} {V s : ℕ} (hA : A ⊆ Finset.Icc 1 V)
    (hcard : 2 ≤ A.card) (hlower : 2 * (V - A.card) + 3 ≤ s)
    (hupper : ∀ x ∈ A, s ≤ V + x) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  by_contra! hnone
  let slot (x : ℕ) := max x (s - x)
  have hmaps : Set.MapsTo slot A (Finset.Icc ((s + 1) / 2) V) := by
    intro x hx
    have hxV := Finset.mem_Icc.mp (hA hx)
    have hs := hupper x hx
    change slot x ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    dsimp [slot]
    omega
  have hinj : (A : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    by_contra hne
    have hsum := hnone x hx y hy hne
    dsimp [slot] at heq
    omega
  have hbound := Finset.card_le_card_of_injOn slot hmaps hinj
  rw [Nat.card_Icc] at hbound
  omega

/-- An interval with `V - A.card` holes supplies `j` distinct terms summing
to `s`. The upper condition is tightest on the smallest `j - 1` members of `A`. -/
theorem exists_restricted_sum {A : Finset ℕ} {V j s : ℕ} (hA : A ⊆ Finset.Icc 1 V)
    (hj : 2 ≤ j) (hcard : j ≤ A.card)
    (hlower : j * (V - A.card) + j * (j + 1) / 2 ≤ s)
    (hupper : ∀ B ⊆ A, B.card = j - 1 → s ≤ V + ∑ x ∈ B, x) :
    ∃ B ⊆ A, B.card = j ∧ ∑ x ∈ B, x = s := by
  induction j generalizing A s with
  | zero => omega
  | succ j ih =>
    by_cases hj' : 2 ≤ j
    · -- Reserve the least term. Its size is at most one plus the number of holes.
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      let x := A.min' hne
      have hx : x ∈ A := Finset.min'_mem _ _
      have hbound : x ≤ V - A.card + 1 := by
        have hsub : A ⊆ Finset.Icc x V := fun y hy =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hy, (Finset.mem_Icc.mp (hA hy)).2⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle
        omega
      have hsize := Finset.card_erase_of_mem hx
      have hV : A.card ≤ V := by simpa [Nat.card_Icc] using Finset.card_le_card hA
      have hholes : V - (A.erase x).card = V - A.card + 1 := by omega
      have hstep : j * (V - (A.erase x).card) + j * (j + 1) / 2 + x ≤ s := by
        rw [hholes, Nat.mul_add, Nat.mul_one]
        have htri : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
        rw [htri, Nat.add_mul j 1, Nat.one_mul] at hlower
        omega
      have hupper' (B : Finset ℕ) (hB : B ⊆ A.erase x) (hBj : B.card = j - 1) :
          s - x ≤ V + ∑ y ∈ B, y := by
        have hxB : x ∉ B := fun h => Finset.notMem_erase _ _ (hB h)
        have hle := hupper (insert x B)
          (Finset.insert_subset hx (hB.trans (Finset.erase_subset _ _)))
          (by rw [Finset.card_insert_of_notMem hxB]; omega)
        rw [Finset.sum_insert hxB] at hle
        omega
      obtain ⟨B, hB, hBj, hsum⟩ := ih ((Finset.erase_subset x A).trans hA)
        hj' (by omega) (by omega) hupper'
      have hxB : x ∉ B := fun h => Finset.notMem_erase _ _ (hB h)
      refine ⟨insert x B, Finset.insert_subset hx (hB.trans (Finset.erase_subset _ _)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxB, hBj]
      · rw [Finset.sum_insert hxB, hsum]
        omega
    · -- Two terms remain.
      have hj1 : j = 1 := by omega
      subst j
      have hpair (x : ℕ) (hx : x ∈ A) : s ≤ V + x := by
        simpa using hupper {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
      obtain ⟨x, hx, y, hy, hne, hsum⟩ :=
        exists_distinct_pair hA (by omega) (by omega) hpair
      refine ⟨{x, y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), ?_, ?_⟩
      · simp [hne]
      · simpa [hne] using hsum

end Erdos361.Reciprocal
