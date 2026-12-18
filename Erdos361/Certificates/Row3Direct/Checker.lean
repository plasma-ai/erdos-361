module

public import Erdos361.Certificates.Cert4A.Checker

/-!
# Kernel checker for the direct class of the doubled pair of row 3

The doubled pair of row 3 on range D for multiples of `60060` bounds every branch
`(C, Π)` at the index `e = 9` with target `b = 3`. The branches are those of
`Cert4A`: labels are the residues `0, …, e - 1` of `ZMod e`, a set of labels is an
increasing list, and `Cert4A.Kernel.cores` lists every valid set `C`. A `Block` holds one set `C`
and the dual certificates of all its branches, in the order of the sublists of the labels
allowed in `Π`. A `Branch` holds `Π`, the common denominator of its multipliers, and the rows
with positive multipliers.

The variables are the widths `c - λ_r` of the labels `r ∈ Π`, where `λ_r` is the least height of
label `r`. The rows are the floor `c - λ_r ≤ c - a₀`, the pure rows `h (c - λ_r) ≤ h c - ℓ₀` and
the mixed rows `h (c - λ_r) + k (c - λ_t) ≤ (h + k) c - ℓ₀`, with `c = 67/220`, `a₀ = 1099/20000`
and `ℓ₀ = 1/2 + a₀`. `branchOK` tests that every row is a valid row of its family, every width
receives load at least one, and the weighted right sides total at most `e μ - (c - a₀)` with
`μ = 3/55`. The right sides are in units of `1/220000`, so all arithmetic is `Nat` literal
arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Direct

/-- The three families of rows of a branch. -/
inductive Family where
  /-- The floor `c - λ_r ≤ c - a₀`, for `r ∈ Π`. -/
  | floor
  /-- Pure rows `h (c - λ_r) ≤ h c - ℓ₀`, for `r ∈ Π`, `2 ≤ h ≤ e` and `b - h r ∈ C`. -/
  | pure
  /-- Mixed rows `h (c - λ_r) + k (c - λ_t) ≤ (h + k) c - ℓ₀`, for `r ≠ t` in `Π`, `h, k ≥ 1`,
  `h + k ≤ 9` and `b - h r - k t ∈ C`. -/
  | mixed

/-- One row of a dual certificate. -/
structure Row where
  /-- The family. -/
  family : Family
  /-- The first label. -/
  r : ℕ
  /-- The second label of a mixed row. -/
  t : ℕ
  /-- The multiplicity of the first label of a pure or mixed row. -/
  h : ℕ
  /-- The multiplicity of the second label of a mixed row. -/
  k : ℕ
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

open Cert4A.Kernel

/-- The right side of a row, times `220000`: `c - a₀`, `h c - ℓ₀` or `(h + k) c - ℓ₀`. -/
def rhs (r : Row) : ℕ :=
  match r.family with
  | .floor => 54911
  | .pure => Nat.sub (Nat.mul r.h 67000) 122089
  | .mixed => Nat.sub (Nat.mul (Nat.add r.h r.k) 67000) 122089

/-- The coefficient of a row on the width of label `x`. -/
def coeff (r : Row) (x : ℕ) : ℕ :=
  match r.family with
  | .floor => cond (Nat.beq x r.r) 1 0
  | .pure => cond (Nat.beq x r.r) r.h 0
  | .mixed => Nat.add (cond (Nat.beq x r.r) r.h 0) (cond (Nat.beq x r.t) r.k 0)

/-- The load of the width of label `x`, scaled by the common denominator. -/
def load (x : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (coeff r x)) (load x rs)

/-- The weighted total of the right sides, scaled by `220000` and the common denominator. -/
def cost : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (rhs r)) (cost rs)

/-- A row is a valid row of its family for the set `C` and the labels `Q` of `Π`. -/
def rowOK (e b : ℕ) (C Q : List ℕ) (r : Row) : Bool :=
  match r.family with
  | .floor => mem r.r Q
  | .pure => mem r.r Q && Nat.ble 2 r.h && Nat.ble r.h e && mem (reflect e b (Nat.mul r.h r.r)) C
  | .mixed =>
    mem r.r Q && mem r.t Q && !Nat.beq r.r r.t && Nat.ble 1 r.h && Nat.ble 1 r.k &&
      Nat.ble (Nat.add r.h r.k) 9 &&
      mem (reflect e b (Nat.add (Nat.mul r.h r.r) (Nat.mul r.k r.t))) C

end Kernel

open Kernel in
/-- The test of one branch's certificate: positive scale, valid rows, load at least one on
every width of a label of `Π`, and weighted right sides at most `e μ - (c - a₀)`. -/
def branchOK (e b : ℕ) (C : List ℕ) (br : Branch) : Bool :=
  Nat.blt 0 br.scale && br.rows.all (rowOK e b C br.labels) &&
    br.labels.all (fun x => Nat.ble br.scale (load x br.rows)) &&
    Nat.ble (Nat.add (Nat.mul 67000 br.scale) (cost br.rows))
      (Nat.add (Nat.mul 12000 (Nat.mul e br.scale)) (Nat.mul 12089 br.scale))

/-- The test of one block: its branches are those of the sublists of the allowed labels, in
order, and each passes `branchOK`. -/
def blockOK (e b : ℕ) (blk : Block) : Bool :=
  blk.branches.map Branch.labels == (Cert4A.Kernel.allowed e b blk.core).sublists &&
    blk.branches.all (branchOK e b blk.core)

end Erdos361.Certificates.Row3Direct
