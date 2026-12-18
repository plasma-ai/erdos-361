module

public import Erdos361.Certificates.T7CapOrders.Checker

/-!
# Kernel checker for the zero-label ceilings at 23/60

A zero-label tail from height `c` modulo `e` bounds the label masses of a saturated profile on
multiples of `420` by the linear program for the conductor ceilings,
at cutoff `s = 23/60` and least scale `a₀ = 1/24`. Labels are
the residues `0, …, e - 1` of `ZMod e`, and a set of labels is an increasing list. The support
`Π` is the set of nonzero labels of positive mass; it misses the target label `b`. A `Branch`
certifies one support, either by a dual certificate, which holds the common denominator of its
multipliers and the rows with positive multipliers, each with its family, its word and the
numerator of its multiplier, or by a word over `Π` whose tail row has right side at most zero,
which no positive masses satisfy.

`indexOK` tests that the branches of an index are those of all supports, in the order of the
sublists of the allowed labels, and that each passes `branchOK`. A dual certificate passes when
every row is a valid row of its family, every variable `μ_0` and `μ_r` (`r ∈ Π`) receives load at
least one, and the weighted right sides total at most `e · 1/12`. The right sides are in units of
`1/120`, the common denominator of `s`, `a₀` and the ceilings `7/20`, `7/30` and `2/15`.
The packing bound defaults to `41/120 = s - a₀`. Row 4 checks the same data at `46/120 = s`
for orders eight, nine and thirteen.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Ceilings

open T7CapOrders.Kernel (mem count sum)

/-- The three families of rows of the linear program of a support. -/
inductive Family where
  /-- (P) packing: `μ_r ≤ s - a₀`, for `r = 0` or `r ∈ Π`. -/
  | pack
  /-- (ii) tail rows: `∑ μ_{r_i} ≤ k s - 1 + c` for words over `Π` with `∑ r_i = b`. -/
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

/-- The certificate of one support. -/
inductive Branch where
  /-- A dual certificate: the labels of `Π`, the common denominator of the multipliers, and the
  rows with positive multipliers. -/
  | dual (labels : List ℕ) (scale : ℕ) (rows : List Row)
  /-- A rejection: the labels of `Π` and a word over `Π` whose tail row has right side at most
  zero. -/
  | reject (labels : List ℕ) (word : List ℕ)

/-- The labels of the support of a branch. -/
def Branch.labels : Branch → List ℕ
  | .dual labels _ _ => labels
  | .reject labels _ => labels

namespace Kernel

/-- The labels allowed in `Π`: the nonzero labels other than the target. -/
def allowed (e b : ℕ) : List ℕ :=
  (List.range e).filter fun x => !Nat.beq x 0 && !Nat.beq x b

/-- The right side of a row with a word of length `k` at the ceiling `c/120`, times `120`. -/
def rhs (c : ℕ) (family : Family) (k : ℕ) (packing : ℕ := 41) : ℕ :=
  match family with
  | .pack => packing
  | .tail => Nat.sub (Nat.add (Nat.mul 46 k) c) 120
  | .zero => cond (Nat.ble k 2) 46 (Nat.sub (Nat.mul 46 k) 74)

/-- The coefficient of a row on the variable of label `t`. -/
def coeff (r : Row) (t : ℕ) : ℕ :=
  match r.family with
  | .zero => Nat.add (count t r.word) (cond (Nat.beq t 0) 1 0)
  | _ => count t r.word

/-- The load of the variable of label `t`, scaled by the common denominator. -/
def load (t : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r t)) (load t rs)

/-- The weighted total of the right sides, scaled by `120` and the common denominator. -/
def cost (c : ℕ) (rows : List Row) (packing : ℕ := 41) : ℕ :=
  match rows with
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhs c r.family r.word.length packing)) (cost c rs packing)

/-- A word of length `2` to `8` over the labels `Q` of `Π` whose labels sum to the target. -/
def wordOK (e b : ℕ) (Q w : List ℕ) : Bool :=
  Nat.ble 2 w.length && Nat.ble w.length 8 && w.all (fun x => mem x Q) &&
    Nat.beq (Nat.mod (sum w) e) b

/-- A row is a valid row of its family for the labels `Q` of `Π`. -/
def rowOK (e b : ℕ) (Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .pack => Nat.beq r.word.length 1 && r.word.all fun x => mem x (0 :: Q)
  | _ => wordOK e b Q r.word

end Kernel

open Kernel in
/-- The test of one support's certificate. A dual certificate needs positive scale, valid rows,
load at least one on `μ_0` and on every `μ_r` with `r ∈ Π`, and weighted right sides at most
`e · 1/12`. A rejection needs a valid word of length `k` with `46 k + c ≤ 120`, that is
`k s - 1 + c/120 ≤ 0`. -/
def branchOK (e b c : ℕ) (branch : Branch) (packing : ℕ := 41) : Bool :=
  match branch with
  | .dual Q scale rows =>
    Nat.blt 0 scale && rows.all (rowOK e b Q) &&
      (0 :: Q).all (fun t => Nat.ble scale (load t rows)) &&
      Nat.ble (cost c rows packing) (Nat.mul 10 (Nat.mul e scale))
  | .reject Q w => wordOK e b Q w && Nat.ble (Nat.add (Nat.mul 46 w.length) c) 120

/-- The test of one index: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def indexOK (e b c : ℕ) (branches : List Branch) (packing : ℕ := 41) : Bool :=
  branches.map Branch.labels == (Kernel.allowed e b).sublists &&
    branches.all (fun branch => branchOK e b c branch packing)

end Erdos361.Certificates.T7Ceilings
