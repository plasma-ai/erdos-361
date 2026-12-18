module

public import Mathlib.Data.List.Sublists

/-!
# Kernel checker for the T3 receiver certificate

The half-pair bound of row 18 on `[5/12, 4/9]` bounds the label masses
of a saturated pair at the indices `e = 11` and `e = 13`, with the target normalized to
`b = e - 1`, by a linear program for every branch `(C, Π)`. Labels are the residues `0, …, e - 1`
of `ZMod e`, and a set of labels is an increasing list. A `Block` holds one set `C` and the dual
certificates of all its branches, in the order of the sublists of the labels allowed in `Π`. A
`Branch` holds `Π`, the common denominator of its multipliers, and the rows with positive
multipliers, each with its family, its word and the numerator of its multiplier.

The right sides are divided by the cutoff `s`. So divided, every right side is nondecreasing in
`s`, and its value at `s = 4/9` bounds it on `(0, 4/9]`. `blockOK` tests that the branches of a
block are those of all sets `Π`, and that each branch's certificate passes `branchOK`: every row is
a valid row of its family, every variable `μ_0` and `μ_r` (`r ∈ Π`) receives load at least one,
and the weighted right sides over `s` total at most `e/4` at `s = 4/9`. They are in units of
`1/4`, split into a positive and a negative part, so all arithmetic is `Nat` literal arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Receivers

/-- The three families of rows of the linear program of a branch. -/
inductive Family where
  /-- (P) packing: `μ_r ≤ s`, for `r = 0` or `r ∈ Π`. -/
  | pack
  /-- (ii) tail rows: `∑ μ_{r_i} ≤ (k + 1) s - 1` for words over `Π` with `b - ∑ r_i ∈ C`. -/
  | tail
  /-- (iii) zero-class rows: `μ_0 + ∑ μ_{r_i} ≤ s + (k s - 1)_+` for words over `Π` with
  `∑ r_i = b`. -/
  | zero

/-- One row of a dual certificate. -/
structure Row where
  /-- The family. -/
  family : Family
  /-- The word of labels; for a packing row, the one label it bounds. -/
  word : List ℕ
  /-- The numerator of the multiplier. -/
  weight : ℕ

/-- The dual certificate of one branch. -/
structure Branch where
  /-- The labels of `Π`, as an increasing list. -/
  labels : List ℕ
  /-- The common denominator of the multipliers. -/
  scale : ℕ
  /-- The rows with positive multipliers. -/
  rows : List Row

/-- The branches of one set `C`. -/
structure Block where
  /-- The set `C`, as an increasing list. -/
  core : List ℕ
  /-- The branches, one for each sublist of the allowed labels. -/
  branches : List Branch

namespace Kernel

/-- `x ∈ l`, on `Nat.beq`. -/
def mem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq x y || mem x l

/-- The number of copies of `x` in `l`, on `Nat.beq`. -/
def count (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq x y) (Nat.succ (count x l)) (count x l)

/-- The sum of a list, on `Nat.add`. -/
def sum : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.add x (sum l)

/-- The label of `b - x` modulo `e`. -/
def reflect (e b x : ℕ) : ℕ := Nat.mod (Nat.add b (Nat.mul (Nat.sub e 1) x)) e

/-- A valid set `C`: it contains `0`, has `(e - 1)/2` labels, and misses `b - C`. -/
def validCore (e b : ℕ) (C : List ℕ) : Bool :=
  mem 0 C && Nat.beq (Nat.add (Nat.mul 2 C.length) 1) e && C.all fun x => !mem (reflect e b x) C

/-- The valid sets `C`, in the order of the sublists of the labels. -/
def cores (e b : ℕ) : List (List ℕ) := (List.range e).sublists.filter (validCore e b)

/-- The labels allowed in `Π`: the nonzero labels outside `b - C`. -/
def allowed (e b : ℕ) (C : List ℕ) : List ℕ :=
  (List.range e).filter fun x => !Nat.beq x 0 && !mem (reflect e b x) C

/-- Four times the positive part of the right side over `s` of a row with a word of length `k`,
at `s = 4/9`. -/
def rhsPos : Family → ℕ → ℕ
  | .pack, _ => 4
  | .tail, k => Nat.mul 4 (Nat.succ k)
  | .zero, k => Nat.add 4 (Nat.sub (Nat.mul 4 k) 9)

/-- Four times the negative part of the right side over `s` of a row, at `s = 4/9`. -/
def rhsNeg : Family → ℕ
  | .tail => 9
  | _ => 0

/-- The coefficient of a row on the variable of label `t`. -/
def coeff (r : Row) (t : ℕ) : ℕ :=
  match r.family with
  | .zero => Nat.add (count t r.word) (cond (Nat.beq t 0) 1 0)
  | _ => count t r.word

/-- The load of the variable of label `t`, scaled by the common denominator. -/
def load (t : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r t)) (load t rs)

/-- The weighted total of the positive parts, scaled by `4` and the common denominator. -/
def costPos : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhsPos r.family r.word.length)) (costPos rs)

/-- The weighted total of the negative parts, scaled by `4` and the common denominator. -/
def costNeg : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhsNeg r.family)) (costNeg rs)

/-- A row is a valid row of its family for the set `C` and the labels `Q` of `Π`. -/
def rowOK (e b : ℕ) (C Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .pack => Nat.beq r.word.length 1 && r.word.all fun x => mem x (0 :: Q)
  | .tail =>
    Nat.ble 1 r.word.length && r.word.all (fun x => mem x Q) && mem (reflect e b (sum r.word)) C
  | .zero =>
    Nat.ble 1 r.word.length && r.word.all (fun x => mem x Q) &&
      Nat.beq (Nat.mod (sum r.word) e) b

end Kernel

open Kernel in
/-- The test of one branch's certificate: positive scale, valid rows, load at least one on
`μ_0` and on every `μ_r` with `r ∈ Π`, and weighted right sides over `s` at most `e/4` at
`s = 4/9`. -/
def branchOK (e b : ℕ) (C : List ℕ) (br : Branch) : Bool :=
  Nat.blt 0 br.scale && br.rows.all (rowOK e b C br.labels) &&
    (0 :: br.labels).all (fun t => Nat.ble br.scale (load t br.rows)) &&
    Nat.ble (costPos br.rows) (Nat.add (Nat.mul e br.scale) (costNeg br.rows))

/-- The test of one block: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def blockOK (e b : ℕ) (blk : Block) : Bool :=
  blk.branches.map Branch.labels == (Kernel.allowed e b blk.core).sublists &&
    blk.branches.all (branchOK e b blk.core)

end Erdos361.Certificates.T3Receivers
