module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-!
# Rechecking a packing certificate at a tighter cap

Only the last inequality of a dual depends on the cap. The dual on the
empty set of dense labels recovers the support, so checking the new
inequalities does not require enumerating the supports a second time.
-/

@[expose] public section

namespace Erdos361.Reciprocal.OuterSlack

open Certificates.LowBandsDense Kernel

/-- Insert a label into an increasing list, omitting duplicates. -/
def addLabel (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.blt x y) (x :: y :: ys)
      (cond (Nat.beq x y) (y :: ys) (y :: addLabel x ys))

/-- All labels with a positive coefficient in one row. -/
def labels (row : Row) : List ℕ :=
  cond (Nat.beq row.mult 0) row.word (row.label :: row.word)

/-- The increasing list of labels of a dual. -/
def support (rows : List (Row × ℕ)) : List ℕ :=
  (rows.flatMap fun p => labels p.1).foldr addLabel []

/-- Strict rows still pass. For duals, check the new mass bound. -/
def bound (d tn td cn cd : ℕ) (D : List ℕ) : Branch → Bool
  | .strict _ => true
  | .dual scale rows =>
    Nat.ble (Nat.mul (Nat.mul tn cd) (Nat.add (Nat.mul D.length scale) (weighted (alpha · D) rows)))
      (Nat.add (Nat.add (Nat.mul (Nat.mul td (Nat.mul d cn)) scale)
        (Nat.mul (Nat.mul td cd) (weighted beta rows)))
        (Nat.mul (Nat.mul tn cd) (weighted (denseCoef · D) rows)))

/-- Match the duals with their dense label sets in the original order. -/
def bounds (d tn td cn cd : ℕ) : List (List ℕ) → List Branch → Bool
  | [], [] => true
  | D :: Ds, br :: brs => bound d tn td cn cd D br && bounds d tn td cn cd Ds brs
  | _, _ => false

/-- Check an LP whose first branch has a dual. -/
def checkLP (select : List ℕ → List ℕ) (d tn td cn cd : ℕ) : List Branch → Bool
  | .dual scale rows :: brs =>
    bounds d tn td cn cd (subsets (select (support rows))) (.dual scale rows :: brs)
  | _ => false

/-- Recheck the mass bounds for a list of LPs. -/
def recheck (d tn td cn cd : ℕ) (certs : List (List Branch)) : Bool :=
  certs.all (checkLP id d tn td cn cd)

/-- The same recheck when dense labels must have occupied doubles. -/
def recheckDoubles (d tn td cn cd : ℕ) (certs : List (List Branch)) : Bool :=
  certs.all (checkLP (doubleLabels d) d tn td cn cd)

end Erdos361.Reciprocal.OuterSlack
