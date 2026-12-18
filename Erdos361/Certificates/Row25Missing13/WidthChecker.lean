module

/-! # Kernel checker for the row-25 missing-thirteen width trees

The cutoff `s` moves over `[41/180, 47/200]`. Each dual treats the shift `47/200 - s` as a
variable, with coefficient one in every row that holds at cutoff `s` and weight `3e/13` in the
objective, so that one dual bounds the widths by `e * (3s - 1/4)/13` on the whole row. Each dual
has a common denominator for its multipliers. Its row bounds and the objective bound are
measured in units of `1/1800`, and its objective weights in units of `1/13`. Positive and
negative coefficient loads are counted separately, so the checker uses only natural arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- A width variable, one of the two auxiliary variables, or the shift of the cutoff. -/
inductive Variable where
  | width (label : Nat)
  | offset
  | slack
  | shift
  deriving DecidableEq

/-- One row of a width dual. -/
inductive Row where
  | site (label : Nat)
  | siteOffset (label : Nat)
  | translation (left right : Nat)
  | offset
  | slack
  | sumAux
  | shift
  | light (left right : Nat)
  | tail (left right : Nat) (rest : List Nat)
  deriving DecidableEq

/-- A node tests a target-word disjunction or supplies a dual of the accumulated rows. -/
inductive WidthTree where
  | dual (scale : Nat) (rows : List (Nat × Row))
  | split (left right : Nat) (rest : List Nat) (light heavy : WidthTree)

namespace WidthKernel

/-- Test membership with the decidable equality of an element. -/
def mem {α : Type} [DecidableEq α] (x : α) (xs : List α) : Bool :=
  xs.any fun y => decide (x = y)

/-- Count copies of an element using decidable equality. -/
def count {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then Nat.succ (count x ys) else count x ys

/-- Add a list of natural numbers using natural addition. -/
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (sum xs)

/-- The positive variables of a row, with multiplicities. -/
def positive : Row → List Variable
  | .site x => [.width x]
  | .siteOffset x => [.width x, .offset, .shift]
  | .translation x y => [.width x, .width y, .shift]
  | .offset => [.offset]
  | .slack => [.slack]
  | .sumAux => [.offset, .slack]
  | .shift => [.shift]
  | .light x y => [.width x, .width y, .shift]
  | .tail x y rest => .width x :: .width y :: rest.map Variable.width ++
    List.replicate (Nat.add rest.length 2) .shift

/-- The negative variables of a row, with the absent summed label omitted. -/
def negative (e : Nat) (support : List Nat) : Row → List Variable
  | .translation x y =>
    let z := Nat.mod (Nat.add x y) e
    cond (mem z support) [.width z] []
  | .light _ _ => [.offset]
  | _ => []

/-- The numerator of a row bound in units of `1/1800`. -/
def rhs : Row → Nat
  | .translation _ _ => 423
  | .shift => 13
  | .light _ _ => 468
  | .tail _ _ rest => Nat.sub (Nat.mul 423 (Nat.add rest.length 2)) 1800
  | _ => 378

/-- The objective weight of a variable in units of `1/13`. -/
def weight (e : Nat) : Variable → Nat
  | .shift => Nat.mul 3 e
  | _ => 13

/-- Verify that a row is an applicable base row or one of the chosen alternatives. -/
def available (support : List Nat) (path : List Row) : Row → Bool
  | .site x | .siteOffset x => mem x support
  | .translation x y => mem x support && mem y support
  | .offset | .slack | .sumAux | .shift => true
  | row@(.light _ _) | row@(.tail _ _ _) => mem row path

/-- Verify a target word over the support and its nonnegative tail bound. -/
def splitOK (e b : Nat) (support : List Nat) (x y : Nat) (rest : List Nat) : Bool :=
  mem x support && mem y support && rest.all (fun r => mem r support) &&
    Nat.beq (Nat.mod (Nat.add (Nat.add x y) (sum rest)) e) b &&
    Nat.ble 1800 (Nat.mul 423 (Nat.add rest.length 2))

/-- The variables checked by a leaf dual. -/
def vars (support : List Nat) : List Variable :=
  .offset :: .slack :: .shift :: support.map Variable.width

/-- The total multiplier-weighted load from lists of occurrences. -/
def load (terms : Row → List Variable) (v : Variable) : List (Nat × Row) → Nat
  | [] => 0
  | (n, row) :: rows => Nat.add (Nat.mul n (count v (terms row))) (load terms v rows)

/-- The total cost in units of `1/1800` before dividing by the multiplier scale. -/
def cost : List (Nat × Row) → Nat
  | [] => 0
  | (n, row) :: rows => Nat.add (Nat.mul n (rhs row)) (cost rows)

/-- Check an exact dual at one leaf. -/
def dualOK (e : Nat) (support : List Nat) (path : List Row)
    (scale : Nat) (rows : List (Nat × Row)) : Bool :=
  Nat.blt 0 scale && rows.all (fun (n, row) => Nat.blt 0 n && available support path row) &&
    (vars support).all (fun v => Nat.ble
      (Nat.add (Nat.mul scale (weight e v)) (Nat.mul 13 (load (negative e support) v rows)))
      (Nat.mul 13 (load positive v rows))) &&
    Nat.ble (cost rows) (Nat.mul scale (Nat.add (Nat.mul 63 e) 378))

end WidthKernel

/-- Check both children of every physical-width disjunction, and every exact dual leaf. -/
def WidthTree.check (e b : Nat) (support : List Nat) (tree : WidthTree)
    (path : List Row := []) : Bool :=
  match tree with
  | .dual scale rows => WidthKernel.dualOK e support path scale rows
  | .split x y rest light heavy => WidthKernel.splitOK e b support x y rest &&
      light.check e b support (.light x y :: path) &&
      heavy.check e b support (.tail x y rest :: path)

end Erdos361.Certificates.Row25Missing13
