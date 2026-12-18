module

public import Erdos361.Certificates.Dense.Checker
public import Erdos361.Certificates.LiteralConductor.KernelSort
public import Erdos361.Certificates.LiteralConductor.Rows

/-! # Kernel checks for the literal conductor bounds -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open Dense.Kernel (load mem sum)

/-- The four kinds of width constraints used by the conductor argument. -/
inductive RowKind
  | site
  | target
  | reflection
  | absent

/-- A width constraint with the numerator of its multiplier. -/
structure Term where
  /-- Which width inequality the word invokes. -/
  kind : RowKind
  /-- The residue labels in the word, with repetition. -/
  word : List ℕ
  /-- The multiplier numerator at the certificate's common scale. -/
  weight : ℕ

/-- The dual for one support and the units that transport it across its orbit. -/
structure Cert where
  /-- The nonzero residue labels. -/
  support : List ℕ
  /-- The common denominator of the multipliers. -/
  scale : ℕ
  /-- The weighted rows used by the dual. -/
  terms : List Term
  /-- One unit per distinct support in the orbit. -/
  units : List ℕ

/-- The labels charged by a width constraint, including both zero charges for reflection. -/
def Term.labels (t : Term) : List ℕ :=
  match t.kind with
  | .reflection => 0 :: 0 :: t.word
  | _ => t.word

/-- The numerator of the width bound with denominator `120`. -/
def Term.cap (d : ℕ) (t : Term) : ℕ :=
  match t.kind with
  | .site => 28
  | .target => Nat.sub (Nat.add (Nat.mul 28 t.word.length) (cond (Nat.beq d 24) 15 28)) 120
  | .reflection => Nat.sub (Nat.mul 28 (Nat.add t.word.length 2)) 120
  | .absent => Nat.mul 28 (Nat.sub t.word.length 1)

/-- Every constraint is of an allowed form and uses only labels present in the support. -/
def termOK (d b : ℕ) (E : List ℕ) (t : Term) : Bool :=
  let final := Nat.mod (sum t.word) d
  let hits := t.word.all (fun r => mem r E) && Nat.beq final b &&
    Nat.ble 4 t.word.length && Nat.ble t.word.length 6
  match t.kind with
  | .site => Nat.beq t.word.length 1 && t.word.all (fun r => mem r (0 :: E))
  | .target | .reflection => hits
  | .absent => t.word.all (fun r => mem r E) && !Nat.beq final b && !mem final (0 :: E) &&
    Nat.ble 1 t.word.length && Nat.ble t.word.length 6

/-- The weighted words, in the format used by the common word-load checker. -/
def Cert.words (c : Cert) : List (List ℕ × ℕ) := c.terms.map fun t => (t.labels, t.weight)

/-- A valid dual uses legal nonnegative rows, loads every label at least once, and has
cost at most `d/30`. Integer cost uses denominator `120 * scale`. -/
def certOK (d b : ℕ) (c : Cert) : Bool :=
  Nat.blt 0 c.scale && c.support.all (fun r => Nat.blt 0 r && Nat.blt r d) &&
    c.terms.all (termOK d b c.support) &&
    (0 :: c.support).all (fun r => Nat.ble c.scale (load r c.words)) &&
    Nat.ble (sum (c.terms.map fun t => Nat.mul t.weight (t.cap d))) (Nat.mul (Nat.mul 4 d) c.scale)

/-- Multiplication by `u` permutes residues and fixes the target. -/
def unitOK (d b u : ℕ) : Bool := Nat.beq (Nat.gcd u d) 1 && Nat.beq (Nat.mod (Nat.mul u b) d) b

/-- The increasing list of support labels multiplied by a unit modulo `d`. -/
def twist (d u : ℕ) (E : List ℕ) : List ℕ :=
  KernelSort.sort Nat.ble (E.map fun r => Nat.mod (Nat.mul u r) d)

/-- All support images listed by the orbit representatives. -/
def images (d : ℕ) (cs : List Cert) : List (List ℕ) :=
  cs.flatMap fun c => c.units.map fun u => twist d u c.support

/-- The chosen unit images are exactly the enumerated supports at this level. -/
def levelOK (d b : ℕ) (level : List (List ℕ)) (cs : List Cert) : Bool :=
  cs.all (fun c => c.units.all (unitOK d b)) &&
    (KernelSort.sort (fun x y => x.lex y Nat.blt) (images d cs) == level)

/-- A closed enumeration whose levels are covered by the unit images of checked duals. -/
structure CheckedCase (d b : ℕ) (levels : ℕ → List (List ℕ)) (certs : ℕ → List Cert) : Prop where
  /-- The empty support starts the enumeration. -/
  empty : levels 0 = [[]]
  /-- Adding one label produces exactly the next level. -/
  grow : ∀ k, Dense.Kernel.grow d b (levels k) = levels (k + 1)
  /-- Unit transports of the certificates cover each enumerated support. -/
  cover : ∀ k, levelOK d b (levels k) (certs k) = true
  /-- Every dual passes the load and cost checks. -/
  duals : ∀ k, (certs k).all (certOK d b) = true

end Erdos361.Certificates.LiteralConductor
