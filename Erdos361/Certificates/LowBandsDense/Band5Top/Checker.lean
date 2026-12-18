module

public import Erdos361.Certificates.LowBandsDense.Checker

/-!
# Kernel check for the band-five top supports

At the cutoff `4/21`, a mass unit is `1/4410`. A whole label costs at most 840 units,
and the budget is 105 units per residue. Each occupied label has a cap from its first
missing multiple and its first pure word hitting the target. Two labels whose sum is
missing can instead be charged 840 units together. The check searches for disjoint
pairs when the individual caps exceed the budget.

The tree adjoins successive larger labels, storing them in reverse order and
carrying masks for the sums of up to one through five labels. It prunes at a
target hit. Periodic supports need no cap. The six exceptional supports at
`(44, 4)` pass by their doubled images of at most five labels.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

open Kernel (aperiodic rotate)

/-- The exceptional supports, without zero and in decreasing order. -/
def exceptions : List (List ℕ) :=
  [[40, 33, 29, 22, 18, 11, 7, 3], [41, 33, 30, 22, 19, 11, 8, 3],
    [40, 33, 29, 22, 18, 14, 11, 7], [40, 33, 29, 25, 22, 18, 11, 7],
    [41, 33, 30, 22, 19, 14, 11, 8], [41, 33, 30, 25, 22, 19, 11, 8]]

/-- A listed exception has at most five doubled residues. -/
def exceptionOK (d b : ℕ) (E : List ℕ) : Bool :=
  Nat.beq d 44 && Nat.beq b 4 && exceptions.contains E &&
    Nat.ble (((0 :: E).map fun r => (r + r) % d).eraseDups.length) 5

/-- The first missing multiple between two and five copies gives a span cap. -/
def spanCap (d : ℕ) (A : List ℕ) (r : ℕ) : ℕ :=
  match [2, 3, 4, 5].find? (fun h => !A.contains ((h * r) % d)) with
  | none => 840
  | some h => 840 - 840 / h

/-- The first pure word hitting the target gives a cap from the dense-label row. -/
def hitCap (d b r : ℕ) : ℕ :=
  match (List.range' 3 d).find? (fun h => Nat.beq ((h * r) % d) b) with
  | none => 840
  | some h => max 420 (840 - 4410 / h)

/-- The individual cap of an occupied label. -/
def labelCap (d b : ℕ) (A : List ℕ) (r : ℕ) : ℕ :=
  min (spanCap d A r) (hitCap d b r)

/-- Cover the labels by individual caps and disjoint pairs with missing sums. -/
def pairsOK (d : ℕ) (A : List ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | _, [], _ => true
  | 0, C, budget => Nat.ble (C.map Prod.snd).sum budget
  | fuel + 1, (r, cap) :: C, budget =>
    (Nat.ble (cap + (C.map Prod.snd).sum) budget) ||
    (Nat.ble cap budget && pairsOK d A fuel C (budget - cap)) ||
    (Nat.ble 840 budget && C.any fun p =>
      !A.contains ((r + p.1) % d) && Nat.blt 840 (cap + p.2) &&
        pairsOK d A fuel (C.erase p) (budget - 840))

/-- A support passes by a box bound, matching, periodicity, or the exceptional projection. -/
def supportOK (d b : ℕ) (E : List ℕ) (sumMask : ℕ) : Bool :=
  Nat.ble (8 * (E.length + 1)) d ||
  let A := 0 :: E
  let C := A.map fun r => (r, labelCap d b A r)
  pairsOK d A A.length C (105 * d) || !aperiodic d sumMask || exceptionOK d b E

/-- The masks of the sums of up to one through five labels. -/
structure Sums where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ

/-- The empty list reaches zero at every length. -/
def emptySums : Sums := ⟨1, 1, 1, 1, 1⟩

/-- When a label is adjoined, a word either uses none or has the new label and a shorter word. -/
def adjoin (d r : ℕ) (R : Sums) : Sums :=
  let one := R.one ||| rotate d 1 r
  let two := R.two ||| rotate d one r
  let three := R.three ||| rotate d two r
  let four := R.four ||| rotate d three r
  let five := R.five ||| rotate d four r
  ⟨one, two, three, four, five⟩

/-- Check a support and its extensions by labels at least `next`, up to `fuel` more labels. -/
def visit (d b : ℕ) (next : ℕ) (E : List ℕ) (R : Sums) : ℕ → Bool
  | 0 => cond (R.five.testBit b) true (supportOK d b E R.five)
  | fuel + 1 =>
    cond (R.five.testBit b) true <|
      supportOK d b E R.five &&
        (List.range' next (d - next)).all fun r =>
          visit d b (r + 1) (r :: E) (adjoin d r R) fuel

/-- Check the subtrees whose first labels are in a list of roots. -/
def check (d b : ℕ) (roots : List ℕ) : Bool :=
  roots.all fun r => visit d b (r + 1) [r] (adjoin d r emptySums) ((d - 2) / 5 - 1)

/-- Join checks of consecutive ranges of roots. -/
theorem check_range_append {d b start first second : ℕ}
    (hfirst : check d b (List.range' start first) = true)
    (hsecond : check d b (List.range' (start + first) second) = true) :
    check d b (List.range' start (first + second)) = true := by
  have hcat : List.range' start first ++ List.range' (start + first) second =
      List.range' start (first + second) := List.range'_append_1
  rw [← hcat, check, List.all_append, Bool.and_eq_true]
  exact ⟨hfirst, hsecond⟩

end Erdos361.Certificates.LowBandsDense.Band5Top
