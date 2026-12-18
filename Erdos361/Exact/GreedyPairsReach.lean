module

public import Erdos361.Exact.ExactSearch
public import Mathlib.Data.Finset.Sort

/-!
# Testing the upper member of a complementary pair

The lower index y of the pair is reachable if some subset already sums to y.
Compute only sums at most the target, extending once for each available term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- All subset sums through n, calculated without enumerating the subsets. -/
def pairReachable (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A.sort (· ≤ ·)).foldr (Exact.extend n) {0}

private theorem foldr_reachable {n x : ℕ} {xs : List ℕ} (hx : xs.Nodup) :
    x ∈ xs.foldr (Exact.extend n) ({0} : Finset ℕ) ↔ x ≤ n ∧ ¬ Avoids xs.toFinset x := by
  induction xs generalizing x with
  | nil =>
    simp [Avoids, eq_comm]
    omega
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hx
    have hnew (D : Finset ℕ) (hD : D ∈ ys.toFinset.powerset) : y ∉ D :=
      fun h => hy (List.mem_toFinset.mp (Finset.mem_powerset.mp hD h))
    simp only [List.foldr_cons, Exact.extend, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image, ih hys, List.toFinset_cons]
    unfold Avoids
    simp only [Finset.powerset_insert, Finset.mem_union, Finset.mem_image]
    push Not
    constructor
    · rintro (⟨hle, D, hD, he⟩ | ⟨⟨z, ⟨_, D, hD, he⟩, hz⟩, hle⟩)
      · exact ⟨hle, D, Or.inl hD, he⟩
      · refine ⟨hle, insert y D, Or.inr ⟨D, hD, rfl⟩, ?_⟩
        rw [Finset.sum_insert (hnew D hD), he, hz]
    · rintro ⟨hle, D, hD | ⟨T, hT, rfl⟩, he⟩
      · exact Or.inl ⟨hle, D, hD, he⟩
      · rw [Finset.sum_insert (hnew T hT)] at he
        exact Or.inr ⟨⟨_, ⟨by omega, T, hT, rfl⟩, he⟩, hle⟩

theorem mem_pairReachable {n x : ℕ} {A : Finset ℕ} :
    x ∈ pairReachable n A ↔ x ≤ n ∧ ¬ Avoids A x := by
  rw [pairReachable, foldr_reachable (Finset.sort_nodup _ _), Finset.sort_toFinset]

end Erdos361.Reciprocal
