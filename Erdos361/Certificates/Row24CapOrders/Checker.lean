module

public import Mathlib.Data.List.Sublists

/-!
# Kernel checker for the small orders of the row 24 pair cap

The gap-4 pair cap at the period `x_n` bounds the
linear program of every branch `(C, Π)` at the indices `e = 9, 11, 13` on the ramp
`61/140 ≤ s ≤ 4/9`, for each cell `(c, a₀)` of tail ceiling and least scale. Labels are the
residues `0, …, e - 1` of `ZMod e`, and a set of labels is an increasing list. A `Block` holds
one set `C` and the dual certificates of all its branches, in the order of the sublists of the
labels allowed in `Π`. A `Branch` holds `Π`, the common denominator of its multipliers, and the
rows with positive multipliers, each with its family, its word and the numerator of its
multiplier.

A `Point` holds the cutoff, the tail ceiling, the least scale, the two dense-zero bounds and the
target `(5s - 1)/11` at one end of the ramp, in units of `1/unit`. Every right side is a convex
function of `s`, so a certificate checked at both ends holds on the ramp. `blockOK` tests that
the branches of a block are those of all sets `Π`, and that each branch's certificate passes
`branchOK`: every row is a valid row of its family, every variable `μ_0` and `μ_r` (`r ∈ Π`)
receives load at least one, and at both ends the weighted right sides total at most `e` times the
target. Truncated subtraction is the positive part, so all arithmetic is `Nat` literal
arithmetic. `Kernel.cores` lists every valid set `C`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- The five families of rows of the linear program of a branch. -/
inductive Family where
  /-- (P) packing: `μ_r ≤ s - a₀`, for `r = 0` or `r ∈ Π`. -/
  | pack
  /-- The dense-zero row `μ_0 ≤ max(s - C_e/2, s/2 - a₀/4)` at `e = 11, 13`, with the ceilings
  `C₁₁ = 1 - 2s` and `C₁₃ = (3 - 4s)/11`. -/
  | dense
  /-- (ii) tail rows: `∑ μ_{r_i} ≤ k s - 1 + c` for words over `Π` with `b - ∑ r_i ∈ C`. -/
  | tail
  /-- (iii) zero-class rows: `μ_0 + ∑ μ_{r_i} ≤ s + (k s - 1)_+ + (c - s)_+` for words over `Π`
  with `∑ r_i = b`. -/
  | zero
  /-- (iv) receiver rows: `∑ μ_{r_i} ≤ k s - 1 + (c - s)_+ + (1 - (k - 1) s - a₀)_+` for words
  over `Π` with `∑ r_i = b` and some `r_i ∈ C`. -/
  | receiver

/-- One row of a dual certificate. -/
structure Row where
  /-- The family. -/
  family : Family
  /-- The word of labels; for a packing or dense-zero row, the one label it bounds. -/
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

/-- The parameters at one end of the ramp, in units of `1/unit`. -/
structure Point where
  /-- The common denominator. -/
  unit : ℕ
  /-- The cutoff `s`. -/
  s : ℕ
  /-- The tail ceiling `c`. -/
  c : ℕ
  /-- The least scale `a₀`. -/
  a0 : ℕ
  /-- The dense-zero bound at `e = 11`. -/
  dense11 : ℕ
  /-- The dense-zero bound at `e = 13`. -/
  dense13 : ℕ
  /-- The target `(5s - 1)/11`. -/
  target : ℕ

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

/-- The right side of a row with a word of length `k` at the index `e` and the point `p`, in
units of `1/p.unit`. -/
def rhs (e : ℕ) (p : Point) : Family → ℕ → ℕ
  | .pack, _ => Nat.sub p.s p.a0
  | .dense, _ => cond (Nat.beq e 11) p.dense11 p.dense13
  | .tail, k => Nat.sub (Nat.add (Nat.mul k p.s) p.c) p.unit
  | .zero, k => Nat.add (Nat.add p.s (Nat.sub (Nat.mul k p.s) p.unit)) (Nat.sub p.c p.s)
  | .receiver, k =>
    Nat.sub (Nat.add (Nat.add (Nat.mul k p.s) (Nat.sub p.c p.s))
      (Nat.sub p.unit (Nat.add (Nat.mul (Nat.sub k 1) p.s) p.a0))) p.unit

/-- The coefficient of a row on the variable of label `t`. -/
def coeff (r : Row) (t : ℕ) : ℕ :=
  match r.family with
  | .zero => Nat.add (count t r.word) (cond (Nat.beq t 0) 1 0)
  | _ => count t r.word

/-- The load of the variable of label `t`, scaled by the common denominator. -/
def load (t : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r t)) (load t rs)

/-- The weighted total of the right sides at the point `p`, scaled by `p.unit` and the common
denominator. -/
def cost (e : ℕ) (p : Point) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhs e p r.family r.word.length)) (cost e p rs)

/-- A row is a valid row of its family for the set `C` and the labels `Q` of `Π`. -/
def rowOK (e b : ℕ) (C Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .pack => Nat.beq r.word.length 1 && r.word.all fun x => mem x (0 :: Q)
  | .dense =>
    (Nat.beq e 11 || Nat.beq e 13) && Nat.beq r.word.length 1 && r.word.all fun x => Nat.beq x 0
  | .tail =>
    Nat.ble 2 r.word.length && Nat.ble r.word.length 8 && r.word.all (fun x => mem x Q) &&
      mem (reflect e b (sum r.word)) C
  | .zero =>
    Nat.ble 1 r.word.length && Nat.ble r.word.length 8 && r.word.all (fun x => mem x Q) &&
      Nat.beq (Nat.mod (sum r.word) e) b
  | .receiver =>
    Nat.ble 2 r.word.length && Nat.ble r.word.length 8 && r.word.all (fun x => mem x Q) &&
      Nat.beq (Nat.mod (sum r.word) e) b && r.word.any fun x => mem x C

end Kernel

open Kernel in
/-- The test of one branch's certificate: positive scale, valid rows, load at least one on
`μ_0` and on every `μ_r` with `r ∈ Π`, and at both ends weighted right sides at most `e` times
the target. -/
def branchOK (e b : ℕ) (p₀ p₁ : Point) (C : List ℕ) (br : Branch) : Bool :=
  Nat.blt 0 br.scale && br.rows.all (rowOK e b C br.labels) &&
    (0 :: br.labels).all (fun t => Nat.ble br.scale (load t br.rows)) &&
    Nat.ble (cost e p₀ br.rows) (Nat.mul e (Nat.mul p₀.target br.scale)) &&
    Nat.ble (cost e p₁ br.rows) (Nat.mul e (Nat.mul p₁.target br.scale))

/-- The test of one block: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def blockOK (e b : ℕ) (p₀ p₁ : Point) (blk : Block) : Bool :=
  blk.branches.map Branch.labels == (Kernel.allowed e b blk.core).sublists &&
    blk.branches.all (branchOK e b p₀ p₁ blk.core)

end Erdos361.Certificates.Row24CapOrders
