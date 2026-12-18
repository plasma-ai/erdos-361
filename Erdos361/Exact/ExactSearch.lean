module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact subset-sum search at a finite endpoint

The state consists of the number already chosen and the reachable sums at most
the target. Each step either skips the next integer or adds it exactly once.
-/

@[expose] public section

namespace Erdos361.Exact

/-- Extend the reachable sums by one new summand and discard sums above the target. -/
def extend (n x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S ∪ ((S.image (x + ·)).filter (· ≤ n))

/-- Search the remaining interval from its largest element down. -/
def search (n : ℕ) : ℕ → ℕ → Finset ℕ → ℕ
  | 0, count, S => if n ∈ S then 0 else count
  | m + 1, count, S =>
    if n ∈ S then 0 else
      max (search n m count S) (search n m (count + 1) (extend n (m + 1) S))

/-- Start with the empty set. -/
def finiteMaximum (m n : ℕ) : ℕ :=
  search n m 0 {0}

private def sums (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A.powerset.image (fun B => ∑ b ∈ B, b)).filter (· ≤ n)

private theorem sums_insert {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) (n : ℕ) :
    sums n (insert x A) = extend n x (sums n A) := by
  ext y
  simp only [sums, extend, Finset.powerset_insert, Finset.image_union, Finset.mem_filter,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hy⟩
    · exact Or.inl ⟨h, hy⟩
    · obtain ⟨_, ⟨B, hB, rfl⟩, he⟩ := h
      rw [Finset.sum_insert (fun h => hx (Finset.mem_powerset.mp hB h))] at he
      exact Or.inr ⟨⟨_, ⟨⟨B, hB, rfl⟩, by omega⟩, he⟩, hy⟩
  · rintro (⟨h, hy⟩ | ⟨⟨z, ⟨⟨B, hB, rfl⟩, _⟩, he⟩, hy⟩)
    · exact ⟨Or.inl h, hy⟩
    · refine ⟨Or.inr ⟨_, ⟨B, hB, rfl⟩, ?_⟩, hy⟩
      rw [Finset.sum_insert (fun h => hx (Finset.mem_powerset.mp hB h))]
      exact he

private theorem avoids_iff (A : Finset ℕ) (n : ℕ) : Avoids A n ↔ n ∉ sums n A := by
  simp [Avoids, sums]

/-- An upper bound on the search is exactly a bound on every avoiding extension. -/
private theorem search_le (n bound m : ℕ) (A : Finset ℕ) (ha : ∀ x ∈ A, m < x) :
    search n m A.card (sums n A) ≤ bound ↔
      ∀ B ⊆ Finset.Icc 1 m, Avoids (A ∪ B) n → (A ∪ B).card ≤ bound := by
  induction m generalizing A with
  | zero =>
    by_cases h : n ∈ sums n A <;> simp [search, avoids_iff, h]
  | succ m ih =>
    rw [search]
    split
    · rename_i h
      refine iff_of_true (Nat.zero_le _) ?_
      intro B _ hab
      have hav : Avoids A n := fun C hc => hab C (Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hc).trans Finset.subset_union_left))
      exact (avoids_iff A n |>.mp hav h).elim
    · have hx : m + 1 ∉ A := fun h => (Nat.lt_irrefl _) (ha _ h)
      have hnew : ∀ x ∈ insert (m + 1) A, m < x := by
        intro x h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_trans (Nat.lt_succ_self m) (ha x h)
      have hi : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [max_le_iff, ← sums_insert hx, ← Finset.card_insert_of_notMem hx,
        ih A (fun x h => Nat.lt_trans (Nat.lt_succ_self m) (ha x h)), ih _ hnew, hi]
      simp only [← Finset.mem_powerset, Finset.powerset_insert, Finset.mem_union,
        Finset.mem_image, Finset.insert_union]
      constructor
      · rintro ⟨hl, hr⟩ B (h | ⟨C, hc, rfl⟩)
        · exact hl B h
        · simpa using hr C hc
      · intro h
        exact ⟨fun B hb => h B (Or.inl hb),
          fun C hc => by simpa using h _ (Or.inr ⟨C, hc, rfl⟩)⟩

theorem finiteMaximum_eq (m n : ℕ) :
    finiteMaximum m n = Reciprocal.intervalMaximumSize m n := by
  have h (b : ℕ) : finiteMaximum m n ≤ b ↔
      ∀ B ⊆ Finset.Icc 1 m, Avoids B n → B.card ≤ b := by
    simpa [finiteMaximum, sums, Finset.filter_singleton] using search_le n b m ∅ (by simp)
  exact le_antisymm ((h _).mpr (fun _ hB ha => Reciprocal.le_intervalMaximumSize hB ha))
    (Reciprocal.intervalMaximumSize_le ((h _).mp le_rfl))

/-- The same computation covers the book's strict endpoint and the catalog's inclusive one. -/
theorem reciprocal_endpoints (k n : ℕ) :
    finiteMaximum ((n - 1) / k) n = strictMaximumSize k n ∧
    finiteMaximum (n / k) n = maximumSize (1 / (k : ℚ)) n := by
  rw [finiteMaximum_eq, finiteMaximum_eq, Reciprocal.strictMaximumSize_eq_intervalMaximumSize,
    Reciprocal.maximumSize_eq_intervalMaximumSize]
  exact ⟨rfl, rfl⟩

end Erdos361.Exact
