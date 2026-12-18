module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Checker

/-! # Shifted certificates for dividing Band 5 quotients

A dividing shifted quotient uses the ordinary onset rows and an extra cap for a pure
word in the zero target class. The cap uses a span shortened by an absent pure word,
or the full cutoff if no shortening is recorded.
-/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

open Band5Transport (Column columns)
open Band5Onset (coeff labels)

/-- The numerator of the available width as a fraction of the cutoff. -/
def widthNum (j : ℕ) : ℕ := if j = 0 then 1 else j - 1

/-- The denominator of the available width as a fraction of the cutoff. -/
def widthDen (j : ℕ) : ℕ := max 1 j

/-- A zero index requests the full width. A positive index certifies an absent pure word. -/
abbrev SpanAllowed (d : ℕ) (A : List ℕ) (i j : ℕ) : Prop :=
  j = 0 ∨ (2 ≤ j ∧ (j * i) % d ∉ A)

/-- The upper bound on the mass of the label, in units of `1/42`. -/
noncomputable def pureCap (h j : ℕ) : ℝ :=
  max (max ((4 : ℝ) * widthNum j / widthDen j) (5 / h)) (8 - 42 / h)

/-- Physical onset rows in the dividing case, with the additional pure-span bound. -/
structure Physical (d r : ℕ) (A : List ℕ) (a : ℝ) (m z : ℕ → ℝ) : Prop where
  onset : Band5Onset.Physical d 0 r A a m z
  spanCap : ∀ i ∈ A, ∀ h j, 4 ≤ h → (h * i) % d = 0 → SpanAllowed d A i j →
    42 * m i ≤ pureCap h j

/-- The ordinary rows and the pure-span caps used by the dividing witnesses. -/
inductive Row where
  | ordinary (row : Band5Onset.Row)
  | span (i h j num den : ℕ)

/-- Signed column occurrences of one dividing row. -/
def Row.terms (d : ℕ) (A : List ℕ) : Row → List Column × List Column
  | .ordinary row => row.terms d A
  | .span i _ _ _ den => (List.replicate den (.mass i), [])

/-- Right-hand side of one dividing row. -/
def Row.bound (d : ℕ) : Row → ℤ
  | .ordinary row => row.bound d
  | .span _ _ _ num _ => num

/-- Arithmetic conditions for the cap to dominate all three thresholds. -/
abbrev SpanOK (d : ℕ) (A : List ℕ) (i h j num den : ℕ) : Prop :=
  i ∈ A ∧ 4 ≤ h ∧ (h * i) % d = 0 ∧ SpanAllowed d A i j ∧ 0 < den ∧
    (4 * widthNum j) * den ≤ num * widthDen j ∧ 5 * den ≤ num * h ∧
    (8 * (h : ℤ) - 42) * (den : ℤ) ≤ (num : ℤ) * (h : ℤ)

/-- Validate a row on its current density branch. -/
def rowOK (d r : ℕ) (A sparse dense : List ℕ) : Row → Bool
  | .ordinary row => Band5Onset.rowOK d 0 r A sparse dense row
  | .span i h j num den => decide (SpanOK d A i h j num den)

/-- A weighted list of dividing rows. -/
abbrev Dual := List (Row × ℕ)

/-- A dividing witness splits at half mass and finishes with exact integer duals. -/
inductive Tree where
  | dual (empty : Bool) (scale : ℕ) (rows : Dual)
  | split (i : ℕ) (left right : Tree)

/-- Check an integer dual with a common denominator. -/
def dualOK (d r : ℕ) (A sparse dense : List ℕ) (empty : Bool) (scale : ℕ)
    (dual : Dual) : Bool :=
  decide (0 < scale) &&
  dual.all (fun (row, _) => rowOK d r A sparse dense row &&
    (row.terms d A).1.all (fun c => (columns A).contains c) &&
    (row.terms d A).2.all (fun c => (columns A).contains c)) &&
  (columns A).all (fun c => decide
    ((if empty then 0 else (scale : ℤ) * ((A.map Column.mass).count c : ℤ)) ≤
      (dual.map fun t => (t.2 : ℤ) * coeff (t.1.terms d A) c).sum)) &&
  let cost := (dual.map fun t => (t.2 : ℤ) * t.1.bound d).sum
  if empty then decide (cost < 0) else decide (cost ≤ (d : ℤ) * (scale : ℤ))

/-- Verify both halves of every split. -/
def treeOK (d r : ℕ) (A sparse dense : List ℕ) : Tree → Bool
  | .dual empty scale rows => dualOK d r A sparse dense empty scale rows
  | .split i left right => A.contains i &&
    treeOK d r A (i :: sparse) dense left && treeOK d r A sparse (i :: dense) right

/-- A key stores the projected order, the actual majority label and the support mask. -/
abbrev Case := ℕ × ℕ × ℕ

/-- A checked dividing witness for one case. -/
abbrev Entry := Case × Tree

/-- Validate the witness for a dividing support. -/
def entryOK : Entry → Bool
  | ((d, r, mask), tree) => treeOK d r (labels d mask) [] [] tree

end Erdos361.Certificates.Band5Dividing
