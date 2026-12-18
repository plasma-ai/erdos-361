module

public import Mathlib.Data.List.Basic

/-! # Structural list sorting for kernel coverage checks

The library sort uses well-founded recursion and does not reduce on these inputs with
`decide +kernel`. A bottom-up merge pass needs only structural recursion. The checker
compares the result to the canonical list, so its soundness needs only preservation of
membership, even when the number of passes is insufficient to finish sorting.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor.KernelSort

variable {α : Type*}

/-- Insert the head of the left list, consuming right-list entries smaller than it. -/
def mergeHead (le : α → α → Bool) (x : α) (xs : List α) (recur : List α → List α) : List α → List α
  | [] => x :: xs
  | y :: ys => cond (le x y) (x :: recur (y :: ys)) (y :: mergeHead le x xs recur ys)

/-- Merge two lists by structural recursion on the left list and then the right list. -/
def merge (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeHead le x xs (merge le xs) ys

/-- Merge adjacent runs in one pass. -/
def pairMerge (le : α → α → Bool) : List (List α) → List (List α)
  | x :: y :: xs => merge le x y :: pairMerge le xs
  | xs => xs

/-- Iterate merge passes, returning the flattened runs when the fuel runs out. -/
def collapse (le : α → α → Bool) : ℕ → List (List α) → List α
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | n + 1, a :: b :: xs => collapse le n (pairMerge le (a :: b :: xs))

/-- Sort lists of up to `2^16` entries by repeatedly merging runs. -/
def sort (le : α → α → Bool) (xs : List α) : List α :=
  collapse le 16 (xs.map fun x => [x])

private theorem mem_mergeHead {le : α → α → Bool} {a x : α} {xs : List α} {recur : List α → List α}
    (hr : ∀ ys, a ∈ recur ys ↔ a ∈ xs ∨ a ∈ ys) (ys : List α) :
    a ∈ mergeHead le x xs recur ys ↔ a ∈ x :: xs ∨ a ∈ ys := by
  induction ys with
  | nil => simp [mergeHead]
  | cons y ys ih =>
    cases h : le x y
    · rw [mergeHead, h, Bool.cond_false]
      simp only [List.mem_cons, ih]
      tauto
    · rw [mergeHead, h, Bool.cond_true]
      simp only [List.mem_cons, hr]
      tauto

private theorem mem_merge (le : α → α → Bool) (a : α) (xs ys : List α) :
    a ∈ merge le xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih => exact mem_mergeHead ih ys

private theorem mem_pairMerge (le : α → α → Bool) (a : α) : ∀ xs : List (List α),
    a ∈ (pairMerge le xs).flatten ↔ a ∈ xs.flatten
  | [] => by simp [pairMerge]
  | [_] => by simp [pairMerge]
  | x :: y :: xs => by
    simp only [pairMerge, List.flatten_cons, List.mem_append, mem_merge, mem_pairMerge le a xs, or_assoc]

private theorem mem_collapse (le : α → α → Bool) (a : α) (n : ℕ) (xs : List (List α)) :
    a ∈ collapse le n xs ↔ a ∈ xs.flatten := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · simp [collapse]
    · simp [collapse]
    · rw [collapse, ih, mem_pairMerge]

/-- The kernel sort preserves membership, independently of the ordering test. -/
theorem mem_sort {le : α → α → Bool} {a : α} {xs : List α} :
    a ∈ sort le xs ↔ a ∈ xs := by
  rw [sort, mem_collapse]
  simp

end Erdos361.Certificates.LiteralConductor.KernelSort
