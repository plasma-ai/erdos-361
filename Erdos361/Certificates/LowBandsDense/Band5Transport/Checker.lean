module

public import Erdos361.Certificates.Dual
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact dual checker for the exceptional Band 5 transport bounds -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- The label that a pair from the dense anchor fiber completes. -/
def shiftedTarget (p r : ℕ) : ℕ := (1 + p - (2 * r) % p) % p

/-- The label of a word. -/
def label (p : ℕ) (W : List ℕ) : ℕ := W.sum % p

/-- A word on the positive labels of the support. -/
def Word (A W : List ℕ) : Prop := W ≠ [] ∧ ∀ i ∈ W, i ≠ 0 ∧ i ∈ A

/-- A completion by three labels in the support. -/
def Completes (p : ℕ) (A : List ℕ) (i j : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (i + j + a + b + c) % p = 1

/-- Necessary inequalities for the physical masses and first positive representatives. -/
structure Physical (p : ℕ) (A : List ℕ) (r : ℕ) (s top : ℝ) (m z : ℕ → ℝ) : Prop where
  cutoff_nonneg : 0 ≤ s
  mass_nonneg : ∀ i ∈ A, 0 ≤ m i
  onset_nonneg : ∀ i ∈ A, 0 ≤ z i
  box : ∀ i ∈ A, m i + z i ≤ s
  onset : ∀ i ∈ A, z 0 ≤ z i
  closure : ∀ W, Word A W →
    (if label p W ∈ A then z (label p W) else s) ≤ (W.map z).sum
  shifted : ∀ W, Word A W → label p W = shiftedTarget p r →
    1 - 2 * top + z 0 ≤ (W.map z).sum
  pair : ∀ i ∈ A, ∀ j ∈ A, (i + j) % p ∉ A ∨ Completes p A i j → m i + m j ≤ s
  zero : s < 2 * m 0 → ∀ W, Word A W → label p W = 1 →
    1 ≤ 2 * (s - m 0) + (W.map z).sum
  dense : ∀ i ∈ A, i ≠ 0 → s < 2 * m i → ∀ W, Word A W → label p W = 1 →
    3 ≤ W.count i → 1 ≤ (W.count i : ℝ) * (s - m i) +
      ((W.filter (· != i)).map z).sum

/-- Cutoff interval, scaled objective, and whether the reserve stays at the anchor. -/
structure Segment where
  lo : ℚ
  hi : ℚ
  slope : ℕ
  intercept : ℚ
  restricted : Bool

/-- The height through which the dense fiber supplies its phases. -/
noncomputable def Segment.top (seg : Segment) (s : ℝ) : ℝ := if seg.restricted then 4 / 21 else s

/-- The columns of a transport LP. -/
inductive Column where
  | cutoff
  | mass (i : ℕ)
  | onset (i : ℕ)
  deriving DecidableEq

instance : BEq Column := ⟨fun x y => decide (x = y)⟩

instance : LawfulBEq Column where
  eq_of_beq := of_decide_eq_true
  rfl := by simp [BEq.beq]

/-- The types of necessary inequalities used by the duals. -/
inductive Row where
  | box (i : ℕ)
  | onset (i : ℕ)
  | closure (W : List ℕ)
  | shifted (W : List ℕ)
  | pair (i j : ℕ)
  | zero (W : List ℕ)
  | dense (i : ℕ) (W : List ℕ)
  | lower
  | upper
  | sparseHalf (i : ℕ)
  | denseHalf (i : ℕ)

/-- Positive and negative coefficient occurrences of a row. -/
def Row.terms (p : ℕ) (A : List ℕ) (seg : Segment) : Row → List Column × List Column
  | .box i => ([.mass i, .onset i], [.cutoff])
  | .onset i => ([.onset 0], [.onset i])
  | .closure W =>
    ([if label p W ∈ A then .onset (label p W) else .cutoff], W.map Column.onset)
  | .shifted W =>
    ([.onset 0], (if seg.restricted then [] else [.cutoff, .cutoff]) ++ W.map Column.onset)
  | .pair i j => ([.mass i, .mass j], [.cutoff])
  | .zero W => ([.mass 0, .mass 0], [.cutoff, .cutoff] ++ W.map Column.onset)
  | .dense i W => (List.replicate (W.count i) (.mass i),
    List.replicate (W.count i) .cutoff ++ (W.filter (· != i)).map Column.onset)
  | .lower => ([], [.cutoff])
  | .upper => ([.cutoff], [])
  | .sparseHalf i => ([.mass i, .mass i], [.cutoff])
  | .denseHalf i => ([.cutoff], [.mass i, .mass i])

/-- Right side of a row. -/
def Row.bound (seg : Segment) : Row → ℚ
  | .shifted _ => if seg.restricted then 2 * (4 / 21) - 1 else -1
  | .zero _ | .dense _ _ => -1
  | .lower => -seg.lo
  | .upper => seg.hi
  | _ => 0

/-- Check a word's letters and positive arity. -/
def wordOK (A W : List ℕ) : Bool := !W.isEmpty && W.all fun i => i != 0 && A.contains i

/-- Check whether three labels complete this pair. -/
def completes (p : ℕ) (A : List ℕ) (i j : ℕ) : Bool :=
  A.any fun a => A.any fun b => A.any fun c => (i + j + a + b + c) % p == 1

/-- Check the physical and branch conditions for one row. -/
def rowOK (p : ℕ) (A : List ℕ) (r : ℕ) (sparse dense : List ℕ) : Row → Bool
  | .box i | .onset i => A.contains i
  | .closure W => wordOK A W
  | .shifted W => wordOK A W && label p W == shiftedTarget p r
  | .pair i j => A.contains i && A.contains j &&
    (!(A.contains ((i + j) % p)) || completes p A i j)
  | .zero W => dense.contains 0 && wordOK A W && label p W == 1
  | .dense i W => A.contains i && i != 0 && dense.contains i &&
    wordOK A W && label p W == 1 && decide (3 ≤ W.count i)
  | .lower | .upper => true
  | .sparseHalf i => sparse.contains i
  | .denseHalf i => dense.contains i

/-- The finite set of columns used in the objective and the checked rows. -/
def columns (A : List ℕ) : List Column :=
  .cutoff :: A.map Column.mass ++ A.map Column.onset

/-- The coefficient of a column in a difference of two lists of occurrences. -/
def coeff (terms : List Column × List Column) (c : Column) : ℚ :=
  (terms.1.count c : ℚ) - (terms.2.count c : ℚ)

/-- The objective is the sum of the masses less the scaled slope times the cutoff. -/
def objective (A : List ℕ) (seg : Segment) : List Column × List Column :=
  (A.map Column.mass, List.replicate seg.slope .cutoff)

/-- A checked dual is a weighted list of typed rows. -/
abbrev Dual := List (Row × ℚ)

/-- Check row validity, coefficient dominance and the right-side cost. -/
def dualOK (p : ℕ) (A : List ℕ) (r : ℕ) (seg : Segment) (sparse dense : List ℕ)
    (dual : Dual) : Bool :=
  dual.all (fun (row, w) =>
    rowOK p A r sparse dense row && decide (0 ≤ w) &&
      (row.terms p A seg).1.all (fun c => (columns A).contains c) &&
      (row.terms p A seg).2.all (fun c => (columns A).contains c)) &&
  (columns A).all (fun c => decide (coeff (objective A seg) c ≤
    (dual.map fun (row, w) => w * coeff (row.terms p A seg) c).sum)) &&
  decide ((dual.map fun (row, w) => w * row.bound seg).sum ≤ seg.intercept)

/-- Partial branching on half mass. A leaf can close before every label is split. -/
inductive Tree where
  | dual (rows : Dual)
  | split (i : ℕ) (left right : Tree)

/-- Verify both sides of each split, accumulating branch hypotheses. -/
def treeOK (p : ℕ) (A : List ℕ) (r : ℕ) (seg : Segment) (sparse dense : List ℕ) :
    Tree → Bool
  | .dual rows => dualOK p A r seg sparse dense rows
  | .split i left right =>
    A.contains i && treeOK p A r seg (i :: sparse) dense left &&
      treeOK p A r seg sparse (i :: dense) right

end Erdos361.Certificates.Band5Transport
