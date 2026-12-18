module

public import Erdos361.Exact.GreedyPairsReach

/-!
# Filling the occupied complementary pairs

Process occupied indices from smallest to largest. At y choose n - y if
no previously available subset sums to y. Otherwise choose y. The output
can be tested for avoidance by one more reachability computation.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Choose the upper member whenever the current subset sums permit it. -/
def greedyPick (n : ℕ) (A : Finset ℕ) (y : ℕ) : ℕ :=
  if y ∈ pairReachable n A then y else n - y

/-- The list is decreasing, so process its tail before its head. -/
def greedyList (n : ℕ) (B : Finset ℕ) : List ℕ → Finset ℕ
  | [] => B
  | y :: ys =>
    let C := greedyList n B ys
    insert (greedyPick n C y) C

/-- Complete the prefix B on the occupied indices T. -/
def greedyPairs (n E : ℕ) (B T : Finset ℕ) : Finset ℕ :=
  greedyList n B ((T ∩ Finset.Ioc E (n / 2)).sort (· ≥ ·))

/-- No term from a processed index is available at the next pair. -/
theorem greedy_list_size {n E u : ℕ} {B : Finset ℕ} {ys : List ℕ}
    (hE : 2 * E + 1 ≤ n) (hB : B ⊆ Finset.Icc 1 E) (hEu : E < u)
    (hys : ys.Pairwise (· > ·)) (hy : ∀ y ∈ ys, E < y ∧ y ≤ n / 2 ∧ y < u) :
    let C := greedyList n B ys
    C ⊆ Finset.Icc 1 (n - E - 1) ∧ C.card = B.card + ys.length ∧
      ∀ x ∈ C, x < u ∨ n < x + u := by
  induction ys generalizing u with
  | nil =>
    simp only [greedyList, List.length_nil, Nat.add_zero, true_and]
    constructor
    · intro x hx
      have := Finset.mem_Icc.mp (hB hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      have := Finset.mem_Icc.mp (hB hx)
      omega
  | cons y ys ih =>
    obtain ⟨hlt, hys⟩ := List.pairwise_cons.mp hys
    obtain ⟨hEy, hyn, hyu⟩ := hy y (List.mem_cons_self ..)
    obtain ⟨hsub, hcard, hsep⟩ := ih hEy hys (fun z hz => by
      have := hy z (List.mem_cons_of_mem y hz)
      exact ⟨this.1, this.2.1, hlt z hz⟩)
    let C := greedyList n B ys
    let p := greedyPick n C y
    have hp : p = y ∨ p = n - y := by unfold p greedyPick; split <;> simp
    have hnew : p ∉ C := fun h => by have := hsep p h; omega
    change insert p C ⊆ _ ∧ (insert p C).card = _ ∧ ∀ x ∈ insert p C, _
    refine ⟨Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hsub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnew, List.length_cons, ← Nat.add_assoc]
      exact congrArg (· + 1) hcard
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · omega
      · have := hsep x h
        omega

/-- Each requested slot contributes exactly one new term. -/
theorem greedy_pairs_size {n E : ℕ} {B T : Finset ℕ} (hE : 2 * E + 1 ≤ n)
    (hB : B ⊆ Finset.Icc 1 E) (hT : T ⊆ Finset.Ioc E (n / 2)) :
    greedyPairs n E B T ⊆ Finset.Icc 1 (n - E - 1) ∧
      (greedyPairs n E B T).card = B.card + T.card := by
  have hs : (T.sort (· ≥ ·)).Pairwise (· > ·) := T.sortedGT_sort.pairwise
  obtain ⟨hsub, hcard, _⟩ := greedy_list_size hE hB (show E < n + 1 by omega) hs
    (fun y hy => by
      have := Finset.mem_Ioc.mp (hT (Finset.mem_sort _ |>.mp hy))
      omega)
  rw [greedyPairs, Finset.inter_eq_left.mpr hT]
  rw [Finset.length_sort] at hcard
  exact ⟨hsub, hcard⟩

end Erdos361.Reciprocal
