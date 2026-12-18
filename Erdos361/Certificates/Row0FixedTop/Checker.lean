module

public import Erdos361.Certificates.Row0Missing13.CensusChecker

/-! # Kernel search for the fixed-top pair cap

At the small orders `d` where the paired early supports can exceed `5/17`, their sumset `W`
has rank one below the reflected cap, contains zero and has a fourfold sumset omitting the
target `b`. The search runs over all such supports in increasing label order, pruning a prefix
as soon as its fourfold sumset hits `b`. At each support of the required rank it checks that
every label `v` outside it reaches `b` with one to three copies of `v` and the remaining copies
of the support. The masks and their sumset updates are those of the missing-13 census.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0FixedTop

open Row0Missing13.CensusKernel

/-- The label `v` is in the support, or `m * v` plus `4 - m` support labels hits `b` for some
`1 ≤ m ≤ 3`. -/
def extraBlocked (d b : ℕ) (sums : Sums) (v : ℕ) : Bool :=
  sums.one.testBit v || (rotate d sums.three (Nat.mod v d)).testBit b ||
    (rotate d sums.two (Nat.mod (Nat.mul 2 v) d)).testBit b ||
    (rotate d sums.one (Nat.mod (Nat.mul 3 v) d)).testBit b

/-- Every label is blocked. -/
def leafOK (d b : ℕ) (sums : Sums) : Bool :=
  (List.range d).all (extraBlocked d b sums)

/-- Search the increasing extensions of a prefix by labels from `start` on. A prefix of the
required rank is a leaf. -/
def search (d b size : ℕ) : ℕ → Sums → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, sums, start =>
    bif Nat.beq (rank d sums.one) size then leafOK d b sums else
      (List.range' start (Nat.sub d start)).all fun x =>
        (extend d sums x).four.testBit b || search d b size fuel (extend d sums x) (Nat.succ x)

/-- The masks of the support `{0}` and its sumsets. -/
def rootSums : Sums := ⟨1, 1, 1, 1⟩

/-- The reflected rank cap `2 + ⌊(d - 2 - f)/4⌋` of a pair of early supports. -/
def pairRank (d : ℕ) : ℕ := Nat.add 2 (Nat.div (Nat.sub (Nat.sub d 2) (Nat.sub 2 (Nat.mod d 2))) 4)

/-- No support of rank `pairRank d - 1` containing zero and omitting `b` in its fourfold sumset
admits an extra label. -/
def pairOK (d b : ℕ) : Bool :=
  search d b (Nat.sub (pairRank d) 1) d rootSums 1

/-- The orders where the reflected rank cap exceeds `5/17` and their nonzero targets compatible
with divisibility by `60060`. -/
def pairCases : List (ℕ × ℕ) := [8, 9, 16, 19, 23, 27].flatMap fun d =>
  (List.range' 1 (Nat.sub d 1)).filterMap fun b =>
    cond (Nat.beq (Nat.mod b (Nat.gcd d 60060)) 0) (some (d, b)) none

end Erdos361.Certificates.Row0FixedTop
