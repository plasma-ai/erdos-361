module

public import Mathlib.Data.List.Sublists

/-!
# Kernel checker for the order-nine doubled cap

At order `9` with target label `3`, a saturated doubled word leaves a half-support `C` of four
labels with `0 ∈ C` that misses `3 - C`, and the positive labels `Π` outside `3 - C`. Labels are
the residues `0, …, 8`, and a set of labels is an increasing list. A `Block` holds one set `C`
and the dual certificates of all its branches, in the order of the sublists of the labels
allowed in `Π`. A `Branch` holds `Π`, the common denominator of its multipliers, and the rows
with positive multipliers, each with its family, its word and the numerator of its multiplier.

`blockOK` tests that the branches of a block are those of all sets `Π`, and that each branch's
certificate passes `branchOK`: every row is a valid row of its family, every variable `μ_0` and
`μ_r` (`r ∈ Π`) receives load at least one, and the weighted right sides total at most
`9 · 16/135`. The right sides are in units of `1/15`, the denominator of the doubled cutoff
`t = 7/15`, so all arithmetic is `Nat` literal arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0Doubled

/-- The three families of rows of the linear program of a branch. -/
inductive Family where
  /-- Packing: `μ_r ≤ t`, for `r = 0` or `r ∈ Π`. -/
  | pack
  /-- Tail rows: `∑ μ_{r_i} ≤ (k + 1) t - 1` for words over `Π` with `3 - ∑ r_i ∈ C`. -/
  | tail
  /-- Zero-class rows: `μ_0 + ∑ μ_{r_i} ≤ t + (k t - 1)_+` for words over `Π` with
  `∑ r_i = 3`. -/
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

/-- The label of `3 - x` modulo `9`. -/
def reflect (x : ℕ) : ℕ := Nat.mod (Nat.add 3 (Nat.mul 8 x)) 9

/-- A valid set `C`: it contains `0`, has four labels, and misses `3 - C`. -/
def validCore (C : List ℕ) : Bool :=
  mem 0 C && Nat.beq (Nat.add (Nat.mul 2 C.length) 1) 9 && C.all fun x => !mem (reflect x) C

/-- The valid sets `C`, in the order of the sublists of the labels. -/
def cores : List (List ℕ) := (List.range 9).sublists.filter validCore

/-- The labels allowed in `Π`: the nonzero labels outside `3 - C`. -/
def allowed (C : List ℕ) : List ℕ :=
  (List.range 9).filter fun x => !Nat.beq x 0 && !mem (reflect x) C

/-- The right side of a row with a word of length `k`, times `15`. -/
def rhs : Family → ℕ → ℕ
  | .pack, _ => 7
  | .tail, k => Nat.sub (Nat.mul 7 k) 8
  | .zero, k => cond (Nat.ble k 2) 7 (Nat.sub (Nat.mul 7 k) 8)

/-- The coefficient of a row on the variable of label `t`. -/
def coeff (r : Row) (t : ℕ) : ℕ :=
  match r.family with
  | .zero => Nat.add (count t r.word) (cond (Nat.beq t 0) 1 0)
  | _ => count t r.word

/-- The load of the variable of label `t`, scaled by the common denominator. -/
def load (t : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r t)) (load t rs)

/-- The weighted total of the right sides, scaled by `15` and the common denominator. -/
def cost : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhs r.family r.word.length)) (cost rs)

/-- A row is a valid row of its family for the set `C` and the labels `Q` of `Π`. -/
def rowOK (C Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .pack => Nat.beq r.word.length 1 && r.word.all fun x => mem x (0 :: Q)
  | .tail =>
    Nat.ble 2 r.word.length && Nat.ble r.word.length 8 && r.word.all (fun x => mem x Q) &&
      mem (reflect (sum r.word)) C
  | .zero =>
    Nat.ble 1 r.word.length && Nat.ble r.word.length 8 && r.word.all (fun x => mem x Q) &&
      Nat.beq (Nat.mod (sum r.word) 9) 3

end Kernel

open Kernel in
/-- The test of one branch's certificate: positive scale, valid rows, load at least one on
`μ_0` and on every `μ_r` with `r ∈ Π`, and weighted right sides at most `16/15`. -/
def branchOK (C : List ℕ) (br : Branch) : Bool :=
  Nat.blt 0 br.scale && br.rows.all (rowOK C br.labels) &&
    (0 :: br.labels).all (fun t => Nat.ble br.scale (load t br.rows)) &&
    Nat.ble (cost br.rows) (Nat.mul 16 br.scale)

/-- The test of one block: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def blockOK (blk : Block) : Bool :=
  blk.branches.map Branch.labels == (Kernel.allowed blk.core).sublists &&
    blk.branches.all (branchOK blk.core)

end Erdos361.Certificates.Row0Doubled
