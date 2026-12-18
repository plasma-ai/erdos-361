module

public import Mathlib.Data.List.Sublists

/-!
# Kernel checker for the T3 pairs certificate

The moving half-pair estimate bounds the label masses of a saturated pair at the indices `e = 7`
and `e = 9`, with the target normalized to `b = 6` and `b = 3`, by a linear program for every
branch `(C, Π)`. Labels are the
residues `0, …, e - 1` of `ZMod e`, and a set of labels is an increasing list. A `Block` holds one
set `C` and the dual certificates of all its branches, in the order of the sublists of the labels
allowed in `Π`. A `Branch` holds `Π`, the common denominator of its multipliers, and the rows with
positive multipliers, each with its family, its word and the numerator of its multiplier.

`blockOK` tests that the branches of a block are those of all sets `Π`, and that each branch's
certificate passes `branchOK`: every row is a valid row of its family, every variable `μ_0` and
`μ_r` (`r ∈ Π`) receives load at least one, and the weighted right sides total at most
`e (3s - 1/2)/7` at both cutoff endpoints `s = 2/5` and `s = 11/24`. The right sides are convex
in `s`, so the endpoints cover the strip. They are in units of `1/120`, so all arithmetic is
`Nat` literal arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Pairs

/-- The three families of rows of the linear program of a branch. -/
inductive Family where
  /-- (P) packing: `μ_r ≤ s`, for `r = 0` or `r ∈ Π`. -/
  | pack
  /-- (ii) tail rows: `∑ μ_{r_i} ≤ k s - 11/20` for words over `Π` with `b - ∑ r_i ∈ C`. -/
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

/-- The right side of a row with a word of length `k`, times `120`, at the cutoff `s/120`. -/
def rhs (s : ℕ) : Family → ℕ → ℕ
  | .pack, _ => s
  | .tail, k => Nat.sub (Nat.mul s k) 66
  | .zero, k => Nat.add s (Nat.sub (Nat.mul s k) 120)

/-- The coefficient of a row on the variable of label `t`. -/
def coeff (r : Row) (t : ℕ) : ℕ :=
  match r.family with
  | .zero => Nat.add (count t r.word) (cond (Nat.beq t 0) 1 0)
  | _ => count t r.word

/-- The load of the variable of label `t`, scaled by the common denominator. -/
def load (t : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r t)) (load t rs)

/-- The weighted total of the right sides at the cutoff `s/120`, scaled by `120` and the common
denominator. -/
def cost (s : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhs s r.family r.word.length)) (cost s rs)

/-- A row is a valid row of its family for the set `C` and the labels `Q` of `Π`. -/
def rowOK (e b : ℕ) (C Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .pack => Nat.beq r.word.length 1 && r.word.all fun x => mem x (0 :: Q)
  | .tail =>
    Nat.ble 2 r.word.length && Nat.ble r.word.length 7 && r.word.all (fun x => mem x Q) &&
      mem (reflect e b (sum r.word)) C
  | .zero =>
    Nat.ble 1 r.word.length && Nat.ble r.word.length 7 && r.word.all (fun x => mem x Q) &&
      Nat.beq (Nat.mod (sum r.word) e) b

end Kernel

open Kernel in
/-- The test of one branch's certificate: positive scale, valid rows, load at least one on
`μ_0` and on every `μ_r` with `r ∈ Π`, and weighted right sides at most `e/10` at `s = 2/5` and
`e/8` at `s = 11/24`. -/
def branchOK (e b : ℕ) (C : List ℕ) (br : Branch) : Bool :=
  Nat.blt 0 br.scale && br.rows.all (rowOK e b C br.labels) &&
    (0 :: br.labels).all (fun t => Nat.ble br.scale (load t br.rows)) &&
    Nat.ble (cost 48 br.rows) (Nat.mul 12 (Nat.mul e br.scale)) &&
    Nat.ble (cost 55 br.rows) (Nat.mul 15 (Nat.mul e br.scale))

/-- The test of one block: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def blockOK (e b : ℕ) (blk : Block) : Bool :=
  blk.branches.map Branch.labels == (Kernel.allowed e b blk.core).sublists &&
    blk.branches.all (branchOK e b blk.core)

/-- The quarter test of one block: at `s = 11/24` the weighted right sides of every branch total
at most `e s/4`. With the test of `branchOK` at `s = 2/5`, where `(3s - 1/2)/7 = s/4`, this bounds
the objective by `s/4` on the strip. -/
def quarterOK (e : ℕ) (blk : Block) : Bool :=
  blk.branches.all fun br =>
    Nat.ble (Nat.mul 4 (Kernel.cost 55 br.rows)) (Nat.mul 55 (Nat.mul e br.scale))

end Erdos361.Certificates.T3Pairs
