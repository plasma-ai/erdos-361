module

/-! # Kernel checker for the missing-thirteen width trees

Each dual has a common denominator for its multipliers. Its row bounds and the objective
bound are measured in units of `1/7500`. Positive and negative coefficient loads are
counted separately, so the checker uses only natural arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

/-- A width variable or one of the two auxiliary variables. -/
inductive Variable where
  | width (label : Nat)
  | offset
  | slack
  deriving DecidableEq

/-- One row of a width dual. -/
inductive Row where
  | site (label : Nat)
  | siteOffset (label : Nat)
  | translation (left right : Nat)
  | offset
  | slack
  | sumAux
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
  | .siteOffset x => [.width x, .offset]
  | .translation x y => [.width x, .width y]
  | .offset => [.offset]
  | .slack => [.slack]
  | .sumAux => [.offset, .slack]
  | .light x y => [.width x, .width y]
  | .tail x y rest => .width x :: .width y :: rest.map Variable.width

/-- The negative variables of a row, with the absent summed label omitted. -/
def negative (e : Nat) (support : List Nat) : Row → List Variable
  | .translation x y =>
    let z := Nat.mod (Nat.add x y) e
    cond (mem z support) [.width z] []
  | .light _ _ => [.offset]
  | _ => []

/-- The numerator of a row bound in units of `1/7500`. -/
def rhs : Row → Nat
  | .translation _ _ => 1750
  | .light _ _ => 1780
  | .tail _ _ rest => Nat.sub (Nat.mul 1750 (Nat.add rest.length 2)) 7500
  | _ => 1720

/-- Verify that a row is an applicable base row or one of the chosen alternatives. -/
def available (support : List Nat) (path : List Row) : Row → Bool
  | .site x | .siteOffset x => mem x support
  | .translation x y => mem x support && mem y support
  | .offset | .slack | .sumAux => true
  | row@(.light _ _) | row@(.tail _ _ _) => mem row path

/-- Verify a target word over the support and its nonnegative tail bound. -/
def splitOK (e b : Nat) (support : List Nat) (x y : Nat) (rest : List Nat) : Bool :=
  mem x support && mem y support && rest.all (fun r => mem r support) &&
    Nat.beq (Nat.mod (Nat.add (Nat.add x y) (sum rest)) e) b &&
    Nat.ble 7500 (Nat.mul 1750 (Nat.add rest.length 2))

/-- The variables checked by a leaf dual. -/
def vars (support : List Nat) : List Variable :=
  .offset :: .slack :: support.map Variable.width

/-- The total multiplier-weighted load from lists of occurrences. -/
def load (terms : Row → List Variable) (v : Variable) : List (Nat × Row) → Nat
  | [] => 0
  | (n, row) :: rows => Nat.add (Nat.mul n (count v (terms row))) (load terms v rows)

/-- The total cost in units of `1/7500` before dividing by the multiplier scale. -/
def cost : List (Nat × Row) → Nat
  | [] => 0
  | (n, row) :: rows => Nat.add (Nat.mul n (rhs row)) (cost rows)

/-- Check an exact dual at one leaf. -/
def dualOK (e : Nat) (support : List Nat) (path : List Row)
    (scale : Nat) (rows : List (Nat × Row)) : Bool :=
  Nat.blt 0 scale && rows.all (fun (n, row) => Nat.blt 0 n && available support path row) &&
    (vars support).all (fun v => Nat.ble (Nat.add scale (load (negative e support) v rows))
      (load positive v rows)) && Nat.ble (cost rows) (Nat.mul scale (Nat.add (Nat.mul 250 e) 1720))

end WidthKernel

/-- Check both children of every physical-width disjunction, and every exact dual leaf. -/
def WidthTree.check (e b : Nat) (support : List Nat) (tree : WidthTree)
    (path : List Row := []) : Bool :=
  match tree with
  | .dual scale rows => WidthKernel.dualOK e support path scale rows
  | .split x y rest light heavy => WidthKernel.splitOK e b support x y rest &&
      light.check e b support (.light x y :: path) &&
      heavy.check e b support (.tail x y rest :: path)

end Erdos361.Certificates.Row0Missing13
