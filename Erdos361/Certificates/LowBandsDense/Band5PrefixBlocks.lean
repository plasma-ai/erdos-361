module

public import Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
import Lean.Elab.Tactic.Omega

/-!
# Assembling subtree checks for a Band 5 shift

An order and marked label can be checked in contiguous blocks of first positive
labels. The proofs join the blocks and check the root using their Boolean results.
The mark is already in the root masks when it is positive. The child with that
label is skipped, and a mark of zero uses the empty seed.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5FastEnumeration

open Kernel (hit)

/-- The passing check of one child gives the block containing only that child. -/
theorem childrenOK_singleton_of_visit {s : Shift} {E : List ℕ} {R : Masks} {fuel x : ℕ}
    (h : (Nat.beq x s.marked || visit s (x + 1) (x :: E) (adjoin s.order x R) fuel) = true) :
    childrenOK s E R fuel x 1 = true := by
  simpa only [childrenOK, List.range'_one, List.all_cons, List.all_nil, Bool.and_true] using h

/-- A checked subtree suffices for its singleton block. -/
theorem childrenOK_singleton_of_child {s : Shift} {E : List ℕ} {R : Masks} {fuel x : ℕ}
    (h : visit s (x + 1) (x :: E) (adjoin s.order x R) fuel = true) :
    childrenOK s E R fuel x 1 = true := by
  apply childrenOK_singleton_of_visit
  rw [Bool.or_eq_true]
  exact Or.inr h

/-- A checked node and its checked children give a checked subtree. -/
theorem visit_of_node_check {s : Shift} {E : List ℕ} {R : Masks} {next fuel : ℕ}
    (h : visit s next E R 0 = true)
    (hchildren : childrenOK s E R fuel next (s.order - next) = true) :
    visit s next E R (fuel + 1) = true := by
  change (hit R.three s.shifted || nodeOK s E R) = true at h
  rw [Bool.or_eq_true] at h
  rcases h with hhit | hnode
  · simp only [visit, hhit, Bool.true_or]
  · exact visit_of_children hnode hchildren

/-- The maximum number of labels that can be adjoined to the root seed. -/
def rootFuel (d r : ℕ) : ℕ :=
  (d - 2) / 3 - (markedSeed r).length

/-- Interpret the checked root subtree as the empty-prefix check. -/
theorem checkPrefix_root_of_visit {d b r : ℕ}
    (h : visit (shift d b r) 1 [] (masks d (markedSeed r)) (rootFuel d r) = true) :
    checkPrefix d b r [] = true :=
  h

/-- The root check alone, including the target-hit test. -/
def rootOK (d b r : ℕ) : Bool :=
  visit (shift d b r) 1 [] (masks d (markedSeed r)) 0

/-- Check the subtrees whose first unmarked positive label is in `[start, start + len)`. -/
def rootChildBlock (d b r start len : ℕ) : Bool :=
  childrenOK (shift d b r) [] (masks d (markedSeed r)) (rootFuel d r - 1) start len

/-- Join two adjacent blocks of first labels. -/
theorem rootChildBlock_append {d b r start m n : ℕ}
    (h₁ : rootChildBlock d b r start m = true)
    (h₂ : rootChildBlock d b r (start + m) n = true) :
    rootChildBlock d b r start (m + n) = true :=
  childrenOK_append h₁ h₂

/-- A single-label block for the mark always passes because the root already uses it. -/
theorem rootChildBlock_skip_mark (d b r : ℕ) :
    rootChildBlock d b r r 1 = true := by
  rw [rootChildBlock, childrenOK, List.all_eq_true]
  intro x hx
  have hx' := List.mem_range'_1.mp hx
  have heq : x = r := by omega
  simp only [heq, show (shift d b r).marked = r from rfl, Nat.beq_refl, Bool.true_or]

private theorem mem_markedSeed {r x : ℕ} (hx : x ∈ markedSeed r) : x = r := by
  by_cases h : r = 0
  · simp [markedSeed, h] at hx
  · simpa [markedSeed, h] using hx

private theorem singletonFuel (d r x : ℕ) :
    (d - 2) / 3 - (x :: markedSeed r).length = rootFuel d r - 1 := by
  unfold rootFuel
  simp only [List.length_cons]
  omega

/-- A block follows from the independently checked singleton prefixes of its unmarked labels. -/
theorem rootChildBlock_of_prefixes {d b r start len : ℕ} (hr : r < d)
    (hend : start + len ≤ d)
    (h : ∀ x ∈ List.range' start len, x ≠ r → checkPrefix d b r [x] = true) :
    rootChildBlock d b r start len = true := by
  let _ : NeZero d := ⟨by omega⟩
  rw [rootChildBlock, childrenOK, List.all_eq_true]
  intro x hx
  rw [Bool.or_eq_true]
  by_cases hxr : x = r
  · left
    change Nat.beq x r = true
    rw [hxr, Nat.beq_refl]
  · right
    have hxd := (List.mem_range'_1.mp hx).2.trans_le hend
    have hseed (y : ℕ) (hy : y ∈ markedSeed r) : y < d := by
      rwa [mem_markedSeed hy]
    change visit (shift d b r) (x + 1) [x] (adjoin d x (masks d (markedSeed r)))
      (rootFuel d r - 1) = true
    rw [adjoin_masks hxd hseed]
    have hprefix := h x hx hxr
    change visit (shift d b r) (x + 1) [x] (masks d (x :: markedSeed r))
      ((d - 2) / 3 - (x :: markedSeed r).length) = true at hprefix
    simpa only [singletonFuel] using hprefix

/-- A block of one unmarked child can use its independently checked prefix. -/
theorem rootChildBlock_singleton {d b r x : ℕ} (hr : r < d) (hx : x < d)
    (h : x ≠ r → checkPrefix d b r [x] = true) :
    rootChildBlock d b r x 1 = true := by
  refine rootChildBlock_of_prefixes hr (by omega) ?_
  intro y hy hyr
  have hy' := List.mem_range'_1.mp hy
  have heq : y = x := by omega
  subst y
  exact h hyr

/-- The root and all first labels suffice. With zero fuel the root has no children to check. -/
theorem checkPrefix_root_of_blocks {d b r : ℕ} (hroot : rootOK d b r = true)
    (hchildren : 0 < rootFuel d r → rootChildBlock d b r 1 (d - 1) = true) :
    checkPrefix d b r [] = true := by
  apply checkPrefix_root_of_visit
  by_cases hfuel : rootFuel d r = 0
  · rw [hfuel]
    exact hroot
  have hd : rootFuel d r = (rootFuel d r - 1) + 1 := by omega
  have hblock : childrenOK (shift d b r) [] (masks d (markedSeed r))
      (rootFuel d r - 1) 1 ((shift d b r).order - 1) = true := hchildren (by omega)
  rw [hd]
  exact visit_of_node_check hroot hblock

/-- The root also follows directly from independently checked first-label prefixes. -/
theorem checkPrefix_root_of_prefixes {d b r : ℕ} (hr : r < d) (hroot : rootOK d b r = true)
    (h : ∀ x, 1 ≤ x → x < d → x ≠ r → checkPrefix d b r [x] = true) :
    checkPrefix d b r [] = true := by
  refine checkPrefix_root_of_blocks hroot (fun _ => rootChildBlock_of_prefixes hr (by omega) ?_)
  intro x hx hxr
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hx
  exact h x h₁ (by omega) hxr

end Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
