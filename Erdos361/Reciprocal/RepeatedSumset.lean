module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A representation of `n` by exactly `h` terms from `A`, allowing repetitions. -/
def HasRepeatedSum (A : Finset ℕ) (h n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = h ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n

/-- The sums of exactly `h` terms from `B`, allowing repetitions. -/
def repeatedSumset (B : Finset ℕ) (h : ℕ) : Finset ℕ :=
  h • B

@[simp] theorem repeatedSumset_zero (B : Finset ℕ) : repeatedSumset B 0 = {0} := rfl

theorem mem_repeatedSumset {B : Finset ℕ} {h t : ℕ} :
    t ∈ repeatedSumset B h ↔ HasRepeatedSum B h t := by
  induction h generalizing t with
  | zero =>
    constructor
    · simp only [repeatedSumset_zero, Finset.mem_singleton]
      rintro rfl
      exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨xs, hlength, _, rfl⟩
      simp [List.length_eq_zero_iff.mp hlength]
  | succ h ih =>
    rw [repeatedSumset, succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨xs, hlen, hmem, rfl⟩ := ih.mp ha
      exact ⟨b :: xs, by simp [hlen], by simpa using And.intro hb hmem,
        by simp [Nat.add_comm]⟩
    · rintro ⟨xs, hlen, hmem, rfl⟩
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        refine ⟨xs.sum, ih.mpr ⟨xs, by simpa using hlen, ?_, rfl⟩, x, ?_, ?_⟩
        · exact fun y hy => hmem y (List.mem_cons_of_mem _ hy)
        · exact hmem x (by simp)
        · simp [Nat.add_comm]

theorem repeatedSumset_subset_Icc {B : Finset ℕ} {L : ℕ}
    (hbounded : B ⊆ Finset.Icc 0 L) (h : ℕ) :
    repeatedSumset B h ⊆ Finset.Icc 0 (h * L) := by
  intro t ht
  obtain ⟨xs, rfl, hmem, rfl⟩ := mem_repeatedSumset.mp ht
  clear ht
  refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ L := (Finset.mem_Icc.mp (hbounded (hmem x (by simp)))).2
    simpa [List.length_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add hx (ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy)))

end Erdos361.Reciprocal
