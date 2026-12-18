module

import Mathlib.Data.List.Basic

/-! # The order-nine consecutive triple of Row 6

A support of order nine is recorded by the depth of each label, from `0` for an absent label to
`3` for a label present in the third slot. Label zero has depth `3`. The three support sizes sum
to `10`, so the other eight depths sum to `7`. If there is a nonzero third-slot label and the
three distinct slots omit the target label, the top pair or middle triple supplies either a
mixed word or two distinct constant-fiber words reaching the target. -/

@[expose] public section

namespace Erdos361.Certificates.Row6O2

/-- Depth lists of a fixed length with the given total rank and entries between `0` and `3`. -/
def depthsOfRank : ℕ → ℕ → List (List ℕ)
  | 0, rank => if rank = 0 then [[]] else []
  | n + 1, rank => (List.range (min 3 rank + 1)).flatMap fun d =>
      (depthsOfRank n (rank - d)).map (d :: ·)

/-- Every bounded depth list of the specified rank occurs in `depthsOfRank`. -/
theorem mem_depthsOfRank (ds : List ℕ) (rank : ℕ) (hs : ds.sum = rank)
    (hb : ∀ d ∈ ds, d ≤ 3) : ds ∈ depthsOfRank ds.length rank := by
  induction ds generalizing rank with
  | nil => simp [depthsOfRank, ← hs]
  | cons d rest ih =>
    have hsum : d + rest.sum = rank := by simpa using hs
    have h₀ : d ≤ 3 := hb d (by simp)
    have h₁ : d ≤ rank := by omega
    simp only [List.length_cons, depthsOfRank]
    refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr ?_, List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
    · have hmin : d ≤ min 3 rank := Nat.le_min.mpr ⟨h₀, h₁⟩
      omega
    · exact ih (rank - d) (by omega) (fun e he => hb e (by simp [he]))

/-- The labels in a slot are precisely the labels of greater depth. -/
def labels (depths : List ℕ) (slot : ℕ) : List ℕ :=
  (List.range 9).filter fun r => decide (slot < depths.getD r 0)

/-- The support words at order nine. A diagonal word has all slots from one fiber. -/
def twoWords (depths : List ℕ) (target : ℕ) : Bool :=
  let A := labels depths 0
  let B := labels depths 1
  let C := labels depths 2
  let nonzeroThird := C.any (· != 0)
  let reaches := A.any fun x => B.any fun y => C.any fun z => (x + y + z) % 9 == target
  let mixedPair := A.any fun x => A.any fun y => (x != y) && ((x + y) % 9 == target)
  let mixedTriple := B.any fun x => B.any fun y => B.any fun z =>
    ((x != y) || (x != z)) && ((x + y + z) % 9 == target)
  let diagonalPairs := A.filter fun x => (2 * x) % 9 == target
  let diagonalTriples := B.filter fun x => (3 * x) % 9 == target
  !nonzeroThird || reaches || mixedPair || mixedTriple ||
    decide (2 ≤ diagonalPairs.length + diagonalTriples.length)

/-- Both target labels pass at every order-nine depth distribution of rank `10`. -/
theorem tripleNineChecked : (depthsOfRank 8 7).all
    (fun ds => twoWords (3 :: ds) 3 && twoWords (3 :: ds) 6) = true := by
  decide +kernel

/-- The word criterion at either target label for an arbitrary admissible depth distribution. -/
theorem twoWords_of_rank {ds : List ℕ} {target : ℕ} (hlen : ds.length = 8) (hs : ds.sum = 7)
    (hb : ∀ d ∈ ds, d ≤ 3) (ht : target = 3 ∨ target = 6) : twoWords (3 :: ds) target = true := by
  have hmem := mem_depthsOfRank ds 7 hs hb
  rw [hlen] at hmem
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp tripleNineChecked ds hmem)
  rcases ht with rfl | rfl
  · exact h.1
  · exact h.2

end Erdos361.Certificates.Row6O2
