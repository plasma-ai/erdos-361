module

public import Erdos361.Certificates.Dense.Checker

/-!
# Kernel checker for the packing LPs of a bounded quotient

For an order `d`, a target `b` and an arity `k`, the supports are increasing lists `E` of
nonzero labels with `k |E| + 2 ≤ d`, grown by levels. The `k`-fold sums `reach d E k` of
`0 :: E` are computed as a mask of residues, by rotations. In the top family a support whose sums hit `b`
is pruned with its extensions; in the shifted family no support is pruned. Each support with
aperiodic sums gives the LPs of the family: one in the top family, and one per label `r` of
`0 :: E` whose shift `b - 2r` the sums miss in the shifted family, with a tail at `2r`.

Each LP has one branch per set `D` of dense labels, listed by `subsets`. A branch passes with a
strict row, whose right side after taking `t/2` from each dense label is negative, or zero on a
row that uses a dense label, or with a dual: nonnegative multipliers `y / scale` on valid rows
that load every label at least once and bound the mass by `d` times the cap.

A row has coefficient `count r word + mult [r = label]` at label `r` and right side
`(t/2) α - β`. Its kinds are a box (`0`), a closure word (`1`), a word beside a dense zero label
(`2`), a word with at least three copies of a dense label (`3`) and a shifted word (`4`). With
`t/2 = tn/td` and the cap `cn/cd` all checks are `Nat` arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

/-- A row of a packing LP. -/
structure Row where
  /-- The kind: box `0`, closure `1`, zero `2`, Lev `3`, shifted `4`. -/
  kind : ℕ
  /-- The label carrying `mult`. -/
  label : ℕ
  /-- The extra coefficient at `label`. -/
  mult : ℕ
  /-- The word, as a list of labels. -/
  word : List ℕ

/-- The certificate of one branch. -/
inductive Branch where
  /-- A row that no masses of the branch satisfy. -/
  | strict (row : Row)
  /-- Rows with multiplier numerators over a common denominator. -/
  | dual (scale : ℕ) (rows : List (Row × ℕ))

namespace Kernel

open Dense.Kernel (mem count sum next)

/-- The residues below `d` as the bits of a mask. -/
def full (d : ℕ) : ℕ :=
  Nat.sub (Nat.shiftLeft 1 d) 1

/-- The rotation of a mask of residues by `a < d`. -/
def rotate (d x a : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.shiftLeft x a) (Nat.shiftRight x (Nat.sub d a))) (full d)

/-- One more label added to the sums: residues already reached, or reached from a reached
residue by one label of `E`. -/
def step (d : ℕ) (E : List ℕ) (R : ℕ) : ℕ :=
  E.foldr (fun a acc => Nat.lor (rotate d R a) acc) R

/-- The residues of the sums of at most `j` labels of `E`, as a mask. -/
def reach (d : ℕ) (E : List ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => step d E (reach d E j)

/-- A residue is reached. -/
def hit (R x : ℕ) : Bool :=
  Nat.testBit R x

/-- No nonzero residue below `d` rotates the mask to itself. -/
def aperiodic (d R : ℕ) : Bool :=
  (List.range' 1 (Nat.sub d 1)).all fun g => !Nat.beq (rotate d R g) R

/-- A support may grow by `r`: the size bound holds and, in the top family, the sums miss `b`. -/
def extendsOK (d b k : ℕ) (top : Bool) (E : List ℕ) (r : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul k (Nat.succ E.length)) 2) d &&
    (!top || !hit (reach d (E ++ [r]) k) b)

/-- The supports that extend `E` by one label above its largest. -/
def children (d b k : ℕ) (top : Bool) (E : List ℕ) : List (List ℕ) :=
  (List.range' (next E) (Nat.sub d (next E))).filterMap fun r =>
    cond (extendsOK d b k top E r) (some (E ++ [r])) none

/-- The supports of the given level and all later levels, for `fuel` levels. -/
def supports (d b k : ℕ) (top : Bool) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, L => L
  | fuel + 1, L => L ++ supports d b k top fuel (L.flatMap (children d b k top))

/-- The shifts of the LPs of a support with aperiodic sums `R`. -/
def shifts (d b : ℕ) (top : Bool) (E : List ℕ) (R : ℕ) : List (Option ℕ) :=
  if top then [none] else
    (0 :: E).filterMap fun r =>
      cond (hit R (Nat.mod (Nat.sub (Nat.add b (Nat.mul 2 d)) (Nat.mul 2 r)) d)) none
        (some (Nat.mod (Nat.mul 2 r) d))

/-- The LPs of an order and target, as a support with a shift. -/
def problems (d b k : ℕ) (top : Bool) : List (List ℕ × Option ℕ) :=
  (supports d b k top d [[]]).flatMap fun E =>
    let R := reach d E k
    cond (aperiodic d R) ((shifts d b top E R).map fun c => (E, c)) []

/-- The sublists of a list, each list of the tail without and then with the head. -/
def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

/-- The coefficient of a row at a label. -/
def coef (row : Row) (r : ℕ) : ℕ :=
  Nat.add (count r row.word) (cond (Nat.beq r row.label) row.mult 0)

/-- The sum of the coefficients of a row over the dense labels. -/
def denseCoef (row : Row) (D : List ℕ) : ℕ :=
  sum (D.map (coef row))

/-- The right side of a row in units of `t/2`, before the constant `β`. -/
def alpha (row : Row) (D : List ℕ) : ℕ :=
  match row.kind with
  | 0 => cond (mem row.label D) 2 1
  | 1 => Nat.mul 2 (Nat.sub row.word.length 1)
  | 2 => Nat.mul 2 (Nat.add row.word.length 2)
  | 3 => Nat.mul 2 (Nat.add row.mult row.word.length)
  | _ => Nat.mul 2 (Nat.add row.word.length 2)

/-- The constant of the right side of a row. -/
def beta (row : Row) : ℕ :=
  cond (Nat.ble row.kind 1) 0 1

/-- The words of `A`. -/
def wordOK (A word : List ℕ) : Bool :=
  word.all fun r => mem r A

/-- The rows of the branch `D` of the support `A` with target `b` and shift `c`. -/
def valid (d b : ℕ) (A D : List ℕ) (c : Option ℕ) (row : Row) : Bool :=
  match row.kind with
  | 0 => Nat.beq row.mult 1 && row.word.isEmpty && mem row.label A
  | 1 => Nat.beq row.mult 0 && wordOK A row.word && Nat.blt 0 row.word.length &&
      !mem (Nat.mod (sum row.word) d) A
  | 2 => Nat.beq row.label 0 && Nat.beq row.mult 2 && mem 0 D && wordOK A row.word &&
      Nat.beq (Nat.mod (sum row.word) d) b
  | 3 => mem row.label D && Nat.ble 3 row.mult && wordOK A row.word &&
      Nat.beq (Nat.mod (Nat.add (Nat.mul row.mult row.label) (sum row.word)) d) b
  | 4 => Nat.beq row.mult 0 && wordOK A row.word &&
      (match c with
        | none => false
        | some s => Nat.beq (Nat.mod (Nat.add s (sum row.word)) d) b)
  | _ => false

/-- A strict row: its right side less the dense half-masses is negative, or zero with a dense
label in the row. -/
def strictOK (d b tn td : ℕ) (A D : List ℕ) (c : Option ℕ) (row : Row) : Bool :=
  valid d b A D c row &&
    (Nat.blt (Nat.mul tn (alpha row D))
        (Nat.add (Nat.mul tn (denseCoef row D)) (Nat.mul td (beta row))) ||
      (Nat.ble (Nat.mul tn (alpha row D))
          (Nat.add (Nat.mul tn (denseCoef row D)) (Nat.mul td (beta row))) &&
        D.any fun r => Nat.blt 0 (coef row r)))

/-- The weighted sum of a row quantity. -/
def weighted (f : Row → ℕ) : List (Row × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2 (f p.1)) (weighted f ps)

/-- A dual: valid rows, unit load on every label, and the mass bound. -/
def dualOK (d b tn td cn cd : ℕ) (A D : List ℕ) (c : Option ℕ) (scale : ℕ)
    (rows : List (Row × ℕ)) : Bool :=
  Nat.blt 0 scale && rows.all (fun p => valid d b A D c p.1) &&
    A.all (fun r => Nat.ble scale (weighted (fun row => coef row r) rows)) &&
    Nat.ble (Nat.mul (Nat.mul tn cd) (Nat.add (Nat.mul D.length scale) (weighted (alpha · D) rows)))
      (Nat.add (Nat.add (Nat.mul (Nat.mul td (Nat.mul d cn)) scale)
        (Nat.mul (Nat.mul td cd) (weighted beta rows)))
        (Nat.mul (Nat.mul tn cd) (weighted (denseCoef · D) rows)))

/-- The certificate of one branch. -/
def branchOK (d b tn td cn cd : ℕ) (A D : List ℕ) (c : Option ℕ) : Branch → Bool
  | .strict row => strictOK d b tn td A D c row
  | .dual scale rows => dualOK d b tn td cn cd A D c scale rows

/-- One certificate per branch, in the order of `subsets`. -/
def branchesOK (d b tn td cn cd : ℕ) (A : List ℕ) (c : Option ℕ) :
    List (List ℕ) → List Branch → Bool
  | [], [] => true
  | D :: Ds, br :: brs => branchOK d b tn td cn cd A D c br && branchesOK d b tn td cn cd A c Ds brs
  | _, _ => false

/-- One list of branch certificates per LP, in order. -/
def checkAll (d b tn td cn cd : ℕ) : List (List ℕ × Option ℕ) → List (List Branch) → Bool
  | [], [] => true
  | (E, c) :: ps, brs :: rest =>
    branchesOK d b tn td cn cd (0 :: E) c (subsets (0 :: E)) brs &&
      checkAll d b tn td cn cd ps rest
  | _, _ => false

/-- The full check of an order and target. -/
def check (d b k : ℕ) (top : Bool) (tn td cn cd : ℕ) (certs : List (List Branch)) : Bool :=
  checkAll d b tn td cn cd (problems d b k top) certs

end Kernel

end Erdos361.Certificates.LowBandsDense
